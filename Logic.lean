import Std

/-!
파인특허법률사무소 · 조문을 함께 적용할 때 달라지는 결론
각 소절은 LOGIC.md에서 지정한 쟁점에만 적용한다. 시점은 같은 단위의 순서값이다.
특히 "가능"은 그 요건을 통과한다는 뜻이다. 개별 사건의 종국 처분을 뜻하지 않는다.
-/
namespace Pine.Logic

private theorem different (a b : Bool) :
    a ≠ b ↔ (a = true ∧ b = false) ∨ (a = false ∧ b = true) := by
  cases a <;> cases b <;> decide

/- L01. 회복이 이루어진 뒤 과거 실시를 평가하는 경우.
g = 추가납부 만료, s = 보전 만료, paid = 회복을 위한 납부, x = 실시.
특허 쪽은 보전기간이 더 늦어 그 기간의 불이행이 소멸 원인인 경우로 한정한다. -/
def restricted (last paid x : Nat) : Bool := decide (last < x ∧ x ≤ paid)

theorem recovery_difference (g s paid x : Nat) (order : g ≤ s) (after : s ≤ paid) :
    restricted g paid x ≠ restricted s paid x ↔ g < x ∧ x ≤ s := by
  rw [different]
  simp [restricted]; omega

theorem recovery_overlap_exists (g s paid : Nat) (after : s < paid) :
    (∃ x, restricted g paid x = true ∧ restricted s paid x = false) ↔ g < s := by
  constructor
  · rintro ⟨x, h, k⟩
    simp [restricted] at h k
    omega
  · intro h
    exact ⟨s, by simp [restricted]; omega, by simp [restricted]⟩

theorem recovery_end (g s paid : Nat) (h : g ≤ s) (k : s < paid) :
    restricted g paid paid = true ∧ restricted s paid paid = true ∧
    restricted g paid (paid + 1) = false := by
  simp [restricted]; omega

/-- 회복 뒤 특정 제3자의 선의·국내·사업 실시 또는 준비 요건을 따로 확인한다. -/
def licenceGate (period domestic goodFaith business : Bool) :=
  period && domestic && goodFaith && business

theorem conduct_without_licence (d b : Bool) :
    licenceGate true d false b = false := by simp [licenceGate]

/- L02. 유효한 최초 국내우선권 주장이 따로 있는 경우.
B에 관해 평가 시점까지 금지사유가 발생했는지 검사한다. 같은 날은 사건 순서로 구분한다. -/
def priorGate (common : Bool) (instant disqualifyingEvent : Nat) :=
  common && decide (instant < disqualifyingEvent)

theorem status_divergence (ok : Bool) (file add event : Nat) (h : file ≤ add) :
    priorGate ok file event ≠ priorGate ok add event ↔
      ok = true ∧ file < event ∧ event ≤ add := by
  cases ok <;> simp [priorGate] <;> omega

theorem no_initial_claim (f a e : Nat) : priorGate false f e = priorGate false a e := rfl

/- L03. 최초 주장이 유효하며 추가할 수 있는 상태라고 가정한다.
addEnd는 최선출원일 기준, withdrawEnd는 해당 선출원일 기준으로 각각 먼저 산정한다. -/
def addGate (file addEnd t : Nat) := decide (file ≤ t ∧ t ≤ addEnd)
def undoGate (withdrawEnd t : Nat) := decide (t ≤ withdrawEnd)

theorem add_without_undo (file addEnd withdrawEnd t : Nat) :
    (addGate file addEnd t = true ∧ undoGate withdrawEnd t = false) ↔
      file ≤ t ∧ withdrawEnd < t ∧ t ≤ addEnd := by
  simp [addGate, undoGate]; omega

theorem no_asymmetry_when_spaced (file addEnd withdrawEnd t : Nat)
    (h : addEnd ≤ withdrawEnd) (a : addGate file addEnd t = true) :
    undoGate withdrawEnd t = true := by
  simp [addGate, undoGate] at *; omega

/-- 추가가 늦은 경우의 두 구현 가설. 법률상 취하간주일을 확정하는 정의가 아니다. -/
def onceOnly (cut add now : Nat) := decide (add ≤ cut ∧ cut < now)
def recheck (cut add now : Nat) := decide (add ≤ now ∧ cut < now)

theorem late_basis (cut add now : Nat) :
    onceOnly cut add now ≠ recheck cut add now ↔ cut < add ∧ add ≤ now := by
  rw [different]
  simp [onceOnly, recheck]; omega

/- L04. 국내우선권을 승계한 분할·분리출원의 특별 취하 창.
ordinary는 일반 기한 검사만의 결과이고 special은 특별규정만의 결과이다. -/
def special (inherited : Bool) (split t : Nat) :=
  inherited && decide (split ≤ t ∧ t ≤ split + 30)

def resolvedUndo (inherited : Bool) (ordinaryEnd split t : Nat) :=
  undoGate ordinaryEnd t || special inherited split t

theorem special_needed (b : Bool) (d s t : Nat) :
    resolvedUndo b d s t ≠ undoGate d t ↔
      b = true ∧ d < t ∧ s ≤ t ∧ t ≤ s + 30 := by
  cases b <;> simp [resolvedUndo, undoGate, special] <;> omega

theorem not_a_global_reopening (d s t : Nat) :
    resolvedUndo false d s t = undoGate d t := by simp [resolvedUndo, special]

/- L05. 동일 허가, 서로 다른 특허, 다른 거절사유가 없다고 가정.
특허법 제90조제7항의 복수 출원 사유만 다룬다. -/
inductive Stage where
  | pending | rejectedOpen | finalRefusal | abandoned | voided | withdrawn
  deriving DecidableEq, Repr

def counts : Stage → Bool
  | .pending | .rejectedOpen => true
  | _ => false

def many (a b : Stage) := counts a && counts b

theorem refusal_is_not_final (a : Stage) : many .rejectedOpen a = many .pending a := rfl

theorem only_other_removed (b : Stage) :
    many Stage.pending b = false ↔ b = .finalRefusal ∨ b = .abandoned ∨
      b = .voided ∨ b = .withdrawn := by cases b <;> decide

theorem sequence_matters :
    many .pending .rejectedOpen = true ∧ many .pending .finalRefusal = false := by decide

/-- 잘못된 동시 갱신기. 이번 판단 자체를 양쪽의 확정 거절로 먼저 써 버린다. -/
def eraseIfBlocked (v : Bool) : Stage := if v then .finalRefusal else .pending

theorem naive_cycle_has_no_solution (blocked : Bool) :
    blocked ≠ many (eraseIfBlocked blocked) (eraseIfBlocked blocked) := by
  cases blocked <;> decide

/-- 선원 규정은 같은 날 협의 불성립·불능으로 거절이 확정된 경우를 따로 둔다. -/
def priorAfterRefusal (failedAgreement : Bool) := failedAgreement

theorem removal_cannot_be_shared : priorAfterRefusal true ≠ counts .finalRefusal := by decide

/- L06. 현행 연장등록 상한. 동일한 날짜축에서 입력한 한도들이다.
5년, 허가 후 14년은 달력으로 먼저 계산한다. 허가 경과규정을 별도로 적용한다. -/
def grantBound (base eligible fiveYearSpan capDate : Nat) :=
  base + min eligible (min fiveYearSpan (capDate - base))

theorem no_shortening (base eligible five cap : Nat) :
    base ≤ grantBound base eligible five cap := by simp [grantBound]

theorem cap_not_cut (base eligible five cap : Nat) (h : cap ≤ base) :
    grantBound base eligible five cap = base := by unfold grantBound; omega

theorem tight_upper_bound (base eligible five cap : Nat) (h : base ≤ cap) :
    grantBound base eligible five cap = min (base + eligible) (min (base + five) cap) := by
  unfold grantBound; omega

/- L07. 기준일 이후의 지연과 차감. a,b는 정해진 차감기간의 일수,
both는 양쪽에 들어간 날, exc는 합집합 안에서 객관적으로 제외된 날이다. -/
def grossDelay (filePlus4 requestPlus3 registered : Nat) :=
  registered - max filePlus4 requestPlus3

def netDelay (gross a b both exc : Nat) := gross - ((a + b - both) - exc)

theorem both_thresholds (f r d : Nat) : 0 < grossDelay f r d ↔ f < d ∧ r < d := by
  unfold grossDelay; omega

theorem difference_exact (g a b common exc : Nat)
    (h : a + b ≤ g) (k : common ≤ min a b) (e : exc ≤ a + b - common) :
    netDelay g a b common exc = (g - (a + b)) + common + exc := by
  unfold netDelay; omega

theorem delay_cannot_grow (g a b common exc : Nat) : netDelay g a b common exc ≤ g := by
  unfold netDelay; omega

/- L08. 다음 날을 달력상 다음 날로 고정하는 반환 검사와 휴일 특례를 비교한다. -/
def timely (last pay : Nat) := decide (pay ≤ last)
def mustReturn (last pay : Nat) := decide (last < pay)

theorem holiday_conflict_region (tomorrow work paid : Nat) :
    (timely work paid = true ∧ mustReturn tomorrow paid = true) ↔
      tomorrow < paid ∧ paid ≤ work := by simp [timely, mustReturn, and_comm]

theorem common_deadline (work paid : Nat) :
    timely work paid = !mustReturn work paid := by
  by_cases h : paid ≤ work
  · simp [timely, mustReturn, h, show ¬ work < paid by omega]
  · simp [timely, mustReturn, h, show work < paid by omega]

/- L09. RO/KR에서 별도 수수료납부서를 쓰는 방식. 휴일·별도번호 등은 분리한다.
아래 결과는 납부서 번호와 보통 납부기간을 동시에 확인한 계산 예시이다. -/
def feeCheck (outer number paid : Nat) :=
  decide (number ≤ paid ∧ paid ≤ number + 1 ∧ paid ≤ outer)

theorem two_numbers (file form outer paid : Nat) (later : file + 1 < form)
    (valid : feeCheck outer form paid = true) : feeCheck outer file paid = false := by
  simp [feeCheck] at *; omega

theorem no_extra_day (outer : Nat) : feeCheck outer outer (outer + 1) = false := by
  simp [feeCheck]

/- L10. 양 끝 월의 일수는 달력에서 주어진다. 초일 불산입, 비휴일, 일 단위만.
사건일이 월말이면 다음 달 1일 기산이다. PCT 규칙 80.2는 사건일의 일수를 쓴다. -/
def domesticDay (fromDays toDays day : Nat) :=
  if day = fromDays then toDays else min day toDays
def treatyDay (toDays day : Nat) := min day toDays
def stepDomestic (a b c day : Nat) := domesticDay b c (domesticDay a b day)
def stepTreaty (b c day : Nat) := treatyDay c (treatyDay b day)

theorem month_example :
    stepDomestic 31 28 31 30 = 31 ∧ domesticDay 31 31 30 = 30 ∧
    stepTreaty 28 31 30 = 28 ∧ treatyDay 31 30 = 30 := by decide

theorem no_clipping (a b c day : Nat) (h : day < a) (k : day < b) :
    stepDomestic a b c day = domesticDay a c day ∧
    stepTreaty b c day = treatyDay c day := by
  simp [stepDomestic, domesticDay, stepTreaty, treatyDay, Nat.ne_of_lt h,
    Nat.ne_of_lt k, Nat.min_eq_left (Nat.le_of_lt k)]

theorem shorter_month (a b c day : Nat) (h : day < a) (k : b < day) (j : day < c) :
    stepTreaty b c day < domesticDay a c day ∧
    domesticDay a c day < stepDomestic a b c day := by
  simp [stepTreaty, treatyDay, stepDomestic, domesticDay, Nat.ne_of_lt h,
    Nat.min_eq_right (Nat.le_of_lt k), Nat.min_eq_left (Nat.le_of_lt j),
    Nat.min_eq_left (show b ≤ c by omega), k, j]

/- L11. 심사청구 시기의 제한만. 별도의 심사청구 종기 등은 통과했다고 둔다. -/
def applicantGate (foreignLang translated paid : Bool) := (!foreignLang || translated) && paid
def thirdGate (expiry now : Nat) := decide (expiry < now)
def replaceGate (inPeriod submitted examRequestedByApplicant : Bool) :=
  inPeriod && submitted && !examRequestedByApplicant

theorem distinct_actors (expiry now : Nat) (h : now ≤ expiry) :
    applicantGate true true true = true ∧ thirdGate expiry now = false := by
  simp [applicantGate, thirdGate, h]

theorem extension_changes_third (basic extended now : Nat) (h : basic ≤ extended) :
    thirdGate basic now ≠ thirdGate extended now ↔ basic < now ∧ now ≤ extended := by
  rw [different]; simp [thirdGate]; omega

theorem replacement_after_request (b s : Bool) : replaceGate b s true = false := by
  simp [replaceGate]

/- L12. 상표 불사용. 상품 B는 항상 청구에 포함한다. useA, useB는 기준 기간 내의
적법한 국내 사용 증명, excuse는 해당 청구에 관한 정당한 불사용 사유 증명이다. -/
def cancelGate (includeA useA useB excuse : Bool) :=
  !((includeA && useA) || useB || excuse)

theorem scope_exact (a b reason : Bool) :
    cancelGate true a b reason ≠ cancelGate false a b reason ↔
    a = true ∧ b = false ∧ reason = false := by
  cases a <;> cases b <;> cases reason <;> decide

theorem cannot_infer_each :
    cancelGate true true false false = false ∧ cancelGate false true false false = true := by
  decide

/- L13. 일부심사등록. 공고일을 0으로 잡은 동월일 월 단위 실험만 한다.
모든 입출력일은 등록 후, 0 ≤ 첫 통지 ≤ 다음 통지 ≤ 이의신청이다. -/
def noticeGate (newLaw : Bool) (notice now : Nat) : Bool :=
  decide (now ≤ 3) || (newLaw && decide (notice ≤ now ∧ now ≤ notice + 3 ∧ now ≤ 12))

theorem outer_limit (b : Bool) (n t : Nat) (h : 12 < t) : noticeGate b n t = false := by
  cases b <;> simp [noticeGate] <;> omega

theorem notice_difference (a b t : Nat) (order : a ≤ b) (seen : b ≤ t) :
    noticeGate true a t ≠ noticeGate true b t ↔
      a + 3 < t ∧ t ≤ b + 3 ∧ t ≤ 12 := by
  rw [different]; simp [noticeGate]; omega

theorem first_filing_matters (a b t : Nat) : noticeGate false a t = noticeGate false b t := by
  simp [noticeGate]

/- L14. 관련디자인의 기본디자인 직접 유사성, 시한, 등록상태만 검사한다.
other는 중간 관련디자인과의 유사성이다. 다른 장애사유가 없다고 둔다. -/
def relatedGate (direct live : Bool) (month : Nat) := direct && live && decide (month ≤ 36)
def chainGate (direct other live : Bool) (month : Nat) :=
  relatedGate (direct || other) live month

theorem only_sibling (live : Bool) (m : Nat) :
    chainGate false true live m ≠ relatedGate false live m ↔ live = true ∧ m ≤ 36 := by
  cases live <;> simp [chainGate, relatedGate]

theorem base_status (d : Bool) (m : Nat) : relatedGate d false m = false := by
  simp [relatedGate]

theorem sibling_also_similar (l : Bool) (m : Nat) :
    chainGate true true l m = relatedGate true l m := rfl

/- L15. 구법상 사후 50년 보호가 적용된 단독 자연인 저작물만.
1962/1963년 경계의 국내 계산. 다른 소멸원인 및 조약상 단기 보호는 별도이다. -/
def yearsFor (death : Nat) : Nat := if death + 50 < 2013 then 50 else 70
def endYear (death : Nat) : Nat := death + yearsFor death
def inclusiveYears (first last : Nat) := last + 1 - first

theorem copyright_switch (death : Nat) :
    yearsFor death = 70 ↔ 1963 ≤ death := by
  unfold yearsFor; split <;> omega

theorem count_years (death : Nat) :
    inclusiveYears (death + 1) (endYear death) = yearsFor death := by
  unfold inclusiveYears endYear; omega

theorem unique_70 (last : Nat) :
    inclusiveYears 1964 last = 70 ↔ last = 2033 := by
  unfold inclusiveYears; omega

theorem public_examples :
    endYear 1962 = 2012 ∧ endYear 1963 = 2033 ∧
    inclusiveYears 1964 2034 = 71 ∧ endYear 1963 ≠ 2034 := by decide

/- L16. PCT 규칙 16bis.1(d)와 (e)의 두 단계를 독립 평가한다.
적용되는 금액의 전액이 수리관청에 들어왔다는 가정. 사건 순서를 숫자로 나타낸다.
step은 각각 보정요구 발송 또는 취하간주 선언이 이루어질 기준 시점이다. -/
def withDeeming (full : Bool) (deadline step receipt : Nat) :=
  full && decide (receipt ≤ deadline ∨ receipt < step)

def calendarOnly (full : Bool) (deadline receipt : Nat) :=
  full && decide (receipt ≤ deadline)

theorem treaty_gap (full : Bool) (due step received : Nat) :
    withDeeming full due step received ≠ calendarOnly full due received ↔
      full = true ∧ due < received ∧ received < step := by
  rw [different]; cases full <;> simp [calendarOnly, withDeeming] <;> omega

theorem strict_before (due step : Nat) (h : due < step) :
    withDeeming true due step step = false := by
  simp [withDeeming]; omega

theorem short_payment (due step received : Nat) :
    withDeeming false due step received = false := rfl

/- L17. 출원심사의 유예. 첫 청구가 통상 기간 안에 있고, 신청도 청구일부터
9개월 이내이며 제3항의 배제사유가 없다는 전제. 한 달 단위의 대응일 표본.
날짜 단위 비교는 이미 계산된 두 마감일 after24와 cap의 대소관계로 따로 표현한다. -/
def targetAllowed (after24 cap target : Nat) :=
  decide (after24 < target ∧ target ≤ cap)

theorem desired_date_exists (after24 cap : Nat) :
    (∃ t, targetAllowed after24 cap t = true) ↔ after24 < cap := by
  constructor
  · rintro ⟨t, h⟩
    simp [targetAllowed] at h
    omega
  · intro h
    exact ⟨cap, by simp [targetAllowed, h]⟩

def deferrable (request wait cap : Nat) := decide (request + wait < cap)
def inclusiveDeferral (request wait cap : Nat) := decide (request + wait ≤ cap)

theorem utility_boundary (r : Nat) : deferrable r 24 36 = true ↔ r < 12 := by
  simp [deferrable]; omega

theorem patent_boundary (r : Nat) : deferrable r 24 60 = true ↔ r < 36 := by
  simp [deferrable]; omega

theorem availability_differs (r : Nat) :
    deferrable r 24 60 ≠ deferrable r 24 36 ↔ 12 ≤ r ∧ r < 36 := by
  rw [different]; simp [deferrable]; omega

theorem late_utility_robust (r : Nat) (h : 12 < r) :
    deferrable r 24 36 = false ∧ inclusiveDeferral r 24 36 = false := by
  simp [deferrable, inclusiveDeferral]; omega

theorem pct_month31 (gap : Nat) (h : gap ≤ 12) :
    deferrable (31 - gap) 24 60 = true ∧ inclusiveDeferral (31 - gap) 24 36 = false := by
  simp [deferrable, inclusiveDeferral]; omega

theorem immediate_filing_control :
    targetAllowed (0 + 24) 36 30 = true ∧ targetAllowed (18 + 24) 60 48 = true ∧
    targetAllowed (18 + 24) 36 48 = false := by decide

/- L18. 손해액 산정 조문의 본문과 연결 요건.
h = 해당 권리 침해 등 공통 전제, intent과 negligent는 평가를 마친 변수다. -/
def damagesClaim (h intent negligent : Bool) := h && (intent || negligent)
def viaClaim (h intent negligent economic : Bool) :=
  damagesClaim h intent negligent && economic
def inParagraph (h intent negligent economic : Bool) :=
  economic && h && (intent || negligent)

theorem relocated_qualification (h i n e : Bool) :
    viaClaim h i n e = inParagraph h i n e := by
  cases h <;> cases i <;> cases n <;> cases e <;> decide

theorem omitted_fault (h i n e : Bool) :
    viaClaim h i n e ≠ (h && e) ↔
    h = true ∧ e = true ∧ i = false ∧ n = false := by
  cases h <;> cases i <;> cases n <;> cases e <;> decide

/- L19. 전용실시권에 질권자와 통상실시권자가 각 한 명까지 있을 때.
'또는'을 당사자 범주 열거로 읽는 모델과 한 명이면 된다는 모델을 대조한다.
법령 해석의 선택이나 별도 재판의 효력을 증명하지 않는다. -/
def allConsents (p l pc lc : Bool) := (!p || pc) && (!l || lc)
def anyConsent (p l pc lc : Bool) := (!p && !l) || (p && pc) || (l && lc)
def documents (p l pd ld : Bool) := (!p || pd) && (!l || ld)

theorem consent_difference (p l pc lc : Bool) :
    allConsents p l pc lc ≠ anyConsent p l pc lc ↔
      p = true ∧ l = true ∧ pc ≠ lc := by
  cases p <;> cases l <;> cases pc <;> cases lc <;> decide

theorem neither_party : allConsents false false false false = true ∧
    anyConsent false false false false = true := by decide

/-- 두 사람 모두 등록상 이해관계인이며, 별도 대항재판 없이 동의서만 제출한다고 가정한다. -/
theorem documents_block_shortcut (p l pc lc : Bool) :
    (anyConsent p l pc lc && documents p l pc lc) = allConsents p l pc lc := by
  cases p <;> cases l <;> cases pc <;> cases lc <;> decide

theorem evidence_is_distinct :
    allConsents true true true true = true ∧ documents true true true false = false := by
  decide

/- L20. 같은 기본디자인에 속한 두 관련디자인이 모두 유효하고,
두 권리 모두를 이전하거나 양쪽 모두에 전용실시권을 설정하는 경우로 한정한다.
기본디자인이 존속한다면 그 권리도 같은 묶음 안에 넣어 검사한다고 가정한다. -/
def groupCheck (sameParty together : Bool) := sameParty && together
def baseOnly (alive sameParty together : Bool) := !alive || groupCheck sameParty together

theorem stale_group (alive sameParty together : Bool) :
    baseOnly alive sameParty together ≠ groupCheck sameParty together ↔
      alive = false ∧ (sameParty = false ∨ together = false) := by
  cases alive <;> cases sameParty <;> cases together <;> decide

theorem simultaneous_not_enough (alive : Bool) :
    groupCheck false true = false ∧ baseOnly alive false true = !alive := by
  cases alive <;> decide

theorem group_control (alive : Bool) : baseOnly alive true true = groupCheck true true := by
  cases alive <;> decide

/- L21. 몰수·교부 문언의 의무와 재량. 해당 행위와 물건 요건을 모두 갖췄고,
그 밖의 법률상 제한이 없다고 놓는다. 개별 형사사건의 주문을 판단하지 않는다. -/
inductive Disposition where
  | neither | confiscation | delivery
  deriving DecidableEq, Repr

def permitted (mandatory claim : Bool) : Disposition → Bool
  | .neither => !mandatory
  | .confiscation => true
  | .delivery => claim

theorem modality_gap (claim : Bool) (act : Disposition) :
    permitted true claim act ≠ permitted false claim act ↔ act = .neither := by
  cases claim <;> cases act <;> decide

theorem delivery_requires_claim (mandatory : Bool) :
    permitted mandatory false .delivery = false := rfl

theorem no_claim_mandatory (d : Disposition) :
    permitted true false d = true ↔ d = .confiscation := by cases d <;> decide

def residual (damage value : Nat) := damage - value
theorem value_limit (d v : Nat) : residual d v + min d v = d := by
  unfold residual; omega

/- L22. 조건이 같을 때 'C여야만 A'와 'C가 아니면 A 불가'의 동치.
각 규정에서 C를 정하는 일은 별개의 해석이다. -/
def onlyIf (act condition : Bool) := !act || condition
def unlessBlocked (act condition : Bool) := !(!condition && act)

theorem necessity_forms (a c : Bool) : onlyIf a c = unlessBlocked a c := by
  cases a <;> cases c <;> decide

theorem necessary_not_sufficient :
    onlyIf false true = true ∧ onlyIf true false = false := by decide

theorem extra_exception (a c e : Bool) :
    onlyIf a c ≠ unlessBlocked a (c || e) ↔ a = true ∧ c = false ∧ e = true := by
  cases a <;> cases c <;> cases e <;> decide

end Pine.Logic
