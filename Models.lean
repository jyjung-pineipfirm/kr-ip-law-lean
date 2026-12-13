import Std

/-!
파인특허법률사무소 · 한국 지식재산 법령 조사
표시 단위와 적용 요건을 드러낸 소형 모델이다. 사건 달력이나 관청의 처분을 계산하지 않는다.
-/

namespace Pine

inductive Role where
  | translationException | order | other
  deriving DecidableEq, Repr

/-- 특허법 제203조. 조문과 분류의 대응은 snapshot.py와 Audit.lean에서 별도로 검사한다. -/
def role203 (p : Nat) : Role :=
  match p with
  | 2 => .translationException
  | 3 => .order
  | _ => .other

def orderMatch (p : Nat) : Bool := decide (role203 p = .order)

theorem order_iff_third (p : Nat) : orderMatch p = true ↔ p = 3 := by
  unfold orderMatch role203
  split <;> simp_all

/-- 존재하는 항을 가리켜도 그 항이 보정명령을 규정하지 않을 수 있다. -/
theorem stale_order : 2 ∈ [1,2,3,4] ∧ orderMatch 2 = false ∧ orderMatch 3 = true := by
  decide

/-- 0은 호를 특정하지 않는 인용. 보정명령의 두 사유를 모두 포함하면
    미제출만을 가리키는 인용과 구별한다. -/
def orderScope (paragraph item cause : Nat) : Prop :=
  orderMatch paragraph = true ∧ (item = 0 ∨ item = cause) ∧ (cause = 1 ∨ cause = 2)

theorem nonfiling_only (p i : Nat) :
    (orderScope p i 1 ∧ ¬orderScope p i 2) ↔ (p = 3 ∧ i = 1) := by
  simp only [orderScope, order_iff_third]
  grind

/-- 발송 이전과 발송 이후 수령 전은 서로 다른 구간이다.
    예시는 접수·발송·수령의 선후 관계가 확정된 경우만 다룬다. -/
theorem dispatch_matters (sent filed received : Nat) (h₁ : sent < filed) (h₂ : filed < received) :
    (filed < received) ∧ ¬(filed < sent) := by omega

/-- 과거에 있던 번호는 삭제, 부재, 기능 변경 중 어느 경로로도 어긋날 수 있다.
    여기서 불일치란 지정한 번호의 상태와 표지 문구에 한정한다. -/
inductive State where | live | deleted | missing
  deriving DecidableEq

def hasWitness (s : State) (phrase : Bool) : Bool := decide (s = .live) && phrase
def changed (s₀ s₁ : State) (before after : Bool) :=
  hasWitness s₀ before && !hasWitness s₁ after

theorem changed_iff (s : State) (q : Bool) :
    changed .live s true q = true ↔ s ≠ .live ∨ q = false := by
  cases s <;> cases q <;> decide

/-- PCT 규칙 96의 수수료표 제4항. 수수료표가 적용되는 전자출원을 전제로 한다.
    비상출원서비스와 별도 감면은 이 모델에 포함하지 않는다. -/
def eReduction (request description claims abstractText : Bool) : Nat :=
  if !request then 100 else if description && claims && abstractText then 300 else 200
theorem complete_coding (r d c a : Bool) :
    eReduction r d c a = 300 ↔ (r = true ∧ d = true ∧ c = true ∧ a = true) := by
  cases r <;> cases d <;> cases c <;> cases a <;> decide

theorem electronic_only_fails : eReduction true true true false = 200 ∧
    eReduction false true true true = 100 := by decide

/-- PCT 40bis.1. 20.5(c)·(d) 또는 20.5bis(c)·(d)의 다른 조건은 충족했다고 둔다.
    규칙상의 국제조사기관 통지 시점과 출원인 제출 시점을 비교한다. -/
def afterStart (event start : Nat) : Prop := start < event
theorem notification_gap (submitted start notified : Nat) (early : submitted < start)
    (late : start < notified) :
    afterStart notified start ∧ ¬afterStart submitted start := by
  unfold afterStart
  omega

theorem same_event_order (start submitted notified : Nat) (h : submitted ≤ notified) :
    afterStart submitted start → afterStart notified start := by
  unfold afterStart
  omega

/-- PCT 22(3), 39(1)(b). 적용 가능한 장의 월 단위 하한만 비교한다. -/
inductive Chapter where | first | second
def pctMonths : Chapter → Nat | .first => 30 | .second => 30
def krMonths : Nat := 2 * 12 + 7
theorem later_limit (c : Chapter) : krMonths = pctMonths c + 1 := by
  cases c <;> decide

/-- 원 기한까지의 서면과 번역문을 분리한다. 각 수치는 해당 경계일을 기준으로 한 순서값.
    30은 '만료일 전 1개월'의 경계. 실제 일수나 월말을 산술로 생성하지 않는다. -/
structure Entry where
  form : Nat
  translation : Nat
  requested : Bool
  alreadyTranslated : Bool

def extended (x : Entry) : Prop :=
  x.requested = true ∧ 30 ≤ x.form ∧ x.form ≤ 31 ∧ x.alreadyTranslated = false

def withinLimit (x : Entry) : Prop :=
  x.form ≤ 31 ∧ (x.translation ≤ 31 ∨ (extended x ∧ x.translation ≤ 32))

theorem extension_scope (x : Entry) (late : 31 < x.translation) :
    withinLimit x ↔ extended x ∧ x.translation ≤ 32 := by
  unfold withinLimit extended
  have h : ¬ x.translation ≤ 31 := by omega
  simp [h]
  grind

theorem blanket_32_fails :
    ¬ withinLimit ⟨32,32,true,false⟩ ∧ withinLimit ⟨31,32,true,false⟩ ∧
    ¬ withinLimit ⟨29,32,true,false⟩ ∧ ¬ withinLimit ⟨31,32,false,false⟩ ∧
    ¬ extended ⟨31,32,true,true⟩ := by
  simp [withinLimit, extended]

/-- PCT 규칙 49.4. 제22조 행위에 필요한 내용은 모두 충족한 경우를 비교한다. -/
def article22Only (content _form57 : Bool) := content
def require57 (content form57 : Bool) := content && form57
theorem no_form_counterexample : article22Only true false ≠ require57 true false := by decide
theorem content_still_matters (f : Bool) : article22Only false f = false := rfl

/-- F 제10조제1항제4호 나·다목. 반올림을 배제하기 위해 결과와 상·하한은 실제 금액의 두 배.
    unpaid는 미납 원금이므로 그 50%의 두 배와 같다. -/
def feeKR (unpaid lower2 upper2 : Nat) : Nat :=
  if unpaid < lower2 then lower2 else if unpaid > upper2 then upper2 else unpaid
def feePCT (unpaid lower2 upper2 : Nat) : Nat := min (max unpaid lower2) upper2

theorem brackets_equiv (u lo hi : Nat) (ok : lo ≤ hi) : feeKR u lo hi = feePCT u lo hi := by
  unfold feeKR feePCT
  split
  · omega
  · split <;> omega

/-- 16bis.2의 상한은 30매 기준 국제출원료의 절반. 하한이 상한 이하여야 한다. -/
theorem receiving_office (unpaid transmittal base30 : Nat) (h : 2*transmittal ≤ base30) :
    feeKR unpaid (2*transmittal) base30 = min (max unpaid (2*transmittal)) base30 :=
  brackets_equiv _ _ _ h

/-- 58bis.2의 하한은 취급료, 상한은 그 두 배. -/
theorem preliminary_exam (unpaid handling : Nat) :
    feeKR unpaid (2*handling) (4*handling) = min (max unpaid (2*handling)) (4*handling) :=
  brackets_equiv _ _ _ (by omega)

theorem bracket_assumption_matters : feeKR 1 8 4 ≠ feePCT 1 8 4 := by decide

/-- PCT 규칙 57.3(a), 58.1(b). 두 만료일이 이미 산정된 통상 사안. -/
theorem later_of_two (demandPlus1 priorityPlus22 day : Nat) :
    day ≤ max demandPlus1 priorityPlus22 ↔
    day ≤ demandPlus1 ∨ day ≤ priorityPlus22 := by omega

/-- 상표법 제60조, 법률 제20697호 부칙 제4조. 월과 일을 환산하지 않는다. -/
inductive Period where
  | months (n : Nat) | days (n : Nat)
  deriving DecidableEq
def trademarkOpposition (publishedBefore : Bool) : Period :=
  if publishedBefore then .months 2 else .days 30
theorem trademark_transition : trademarkOpposition true ≠ trademarkOpposition false := by decide

/-- 제68조의 두 경로. 기준일 당일의 해석을 피하고 각 조건을 독립적으로 입력받는다.
    기본 전제는 일부심사등록 후이며 noticeWindow는 침해 통지를 받은 자의 적기 신청. -/
def designOpposition (ordinary newFiling noticeWindow pastLongStop : Bool) : Bool :=
  ordinary || (newFiling && noticeWindow && !pastLongStop)
theorem stop_only_notice (a f n : Bool) : designOpposition a f n true = a := by
  simp [designOpposition]
theorem old_design (a n stop : Bool) : designOpposition a false n stop = a := by
  simp [designOpposition]
theorem distinct_windows : designOpposition false true true false = true := by decide

/-- 파리협약 4C(1)의 통상 우선기간. -/
inductive Kind where | patent | utility | mark | design
def paris : Kind → Nat | .patent | .utility => 12 | .mark | .design => 6
def koreanPriority : Kind → Nat
  | .patent => 1*12
  | .utility => 1*12
  | .mark => 6
  | .design => 6
theorem paris_terms (k : Kind) : koreanPriority k = paris k := by cases k <;> decide

/-- 마드리드 제5조, 헤이그 공통규칙 18. 기산점 및 예외가 달라 수치만 비교한다. -/
def madridBase (declared : Bool) := if declared then 18 else 12
def hagueBase (declared : Bool) := if declared then 12 else 6
theorem declarations : madridBase true = 18 ∧ hagueBase true = 12 ∧
    14 < madridBase true ∧ 14 ≠ madridBase true := by decide

/-- 헤이그협정 제17조의 일반적 5년 단위. 설정 시점·갱신 사실은 별도 확인 대상. -/
theorem hague_cycles : 5 + 2*5 = 15 ∧ 5 + 3*5 = 20 := by decide

/-- 베른협약 제7조 및 저작권법 제39조·제44조. 공통 기산 가정에서 사망 후 연수 비교. -/
theorem berne_minimum (deathYear : Nat) : deathYear + 50 ≤ deathYear + 70 := by omega

/-- TRIPS 제18조의 하한을 최초 등록과 임의 횟수의 갱신에 각각 적용한다. -/
theorem mark_cycles (renewals : Nat) : 7 * (renewals + 1) ≤ 10 * (renewals + 1) := by omega

/-- 특허법 제88조 및 TRIPS 제33조의 만료 기준점. 연장 없는 보통 출원의 동일 월·일 가정.
    등록 후 20년을 더하는 계산의 오차는 등록까지의 연수와 같다. -/
def patentExpiry (filed : Nat) := filed + 20
theorem grant_is_not_origin (filed granted : Nat) (later : filed < granted) :
    patentExpiry filed < granted + 20 ∧
    (granted + 20) - patentExpiry filed = granted - filed := by
  unfold patentExpiry
  omega

/-- 베른·TRIPS의 최소기간과 달리 선언에 의존하는 기간에는 구체적인 제약이 더 있다.
    마드리드의 이의신청 예외를 누락한 일률적 판단에 대한 반례.
    allowedOutside는 제5조(2)(c)의 추가 요건을 모두 충족했다는 별도 전제다. -/
def notificationWindow (by18 basedOnOpposition allowedOutside : Bool) : Bool :=
  by18 || (basedOnOpposition && allowedOutside)
theorem madrid_exception :
    notificationWindow false true true = true ∧
    notificationWindow false false true = false ∧
    notificationWindow false true false = false := by decide

/-- PCT 규칙 49.6(f)의 국내법 불합치 통지를 별도 입력으로 둔다.
    독립적인 국내 구제수단의 존재는 입력에도 결론에도 포함하지 않는다. -/
def rule496 (notified eligible : Bool) := !notified && eligible
theorem kr_notification (eligible : Bool) : rule496 true eligible = false := by
  simp [rule496]

/-- 징수규칙 제8조제2항과 제15항을 예외 없이 동시에 적용하는 단순 구현의 반례.
    접수 다음 날이 휴일이고 그 다음 날이 첫 근무일이라는 가정이다. -/
def onTime (nextWorking payment : Nat) : Prop := payment ≤ nextWorking
def literalReturn (nextDay payment : Nat) : Prop := nextDay < payment
theorem holiday_collision : onTime 2 2 ∧ literalReturn 1 2 := by
  unfold onTime literalReturn
  decide

end Pine
