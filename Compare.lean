import Std

/-!
파인특허법률사무소 · 한국 지식재산 법령과 IP5 비교
각 소절은 COMPARE.md에서 지정한 쟁점에만 적용한다. 날짜는 같은 단위의 순서값이다.
불리한지, 불합리한지는 여기서 증명하지 않는다. 조문을 옮긴 조건이 언제 갈리는지만 증명한다.
유럽은 유럽특허조약을 쓰고, 조약이 정하지 않는 침해·실시권은 COMPARE.md에 적은 대표 규정을 쓴다.
-/
namespace Pine.Compare

inductive Office where
  | kr | us | ep | jp | cn
  deriving DecidableEq, Repr

/-- 한국을 뺀 네 곳에서 모두 인정되는가. -/
def four (f : Office → Bool) : Bool := f .us && f .ep && f .jp && f .cn

/-- 네 곳은 모두 인정하고 한국만 인정하지 않는가. -/
def lone (f : Office → Bool) : Bool := four f && !f .kr

theorem lone_iff (f : Office → Bool) :
    lone f = true ↔
      f .us = true ∧ f .ep = true ∧ f .jp = true ∧ f .cn = true ∧ f .kr = false := by
  simp [lone, four, and_assoc]

/- 기간을 놓친 사정의 정도. 0 불가항력, 1 상당한 주의를 다함,
2 상당한 주의까지는 아니지만 정당한 사유로 볼 여지가 있음, 3 고의가 아닌 부주의, 4 고의.
한 줄로 세운 것은 모델의 가정이다. -/
inductive Standard where
  | noRelief | forceMajeure | dueCare | justCause | notDeliberate | anyCause
  deriving DecidableEq, Repr

/-- j는 '정당한 사유'가 받아들이는 상한이다. 1이면 상당한 주의와 같고 2이면 그보다 넓다. -/
def Standard.admits (j : Nat) : Standard → Nat → Bool
  | .noRelief, _ => false
  | .forceMajeure, c => decide (c = 0)
  | .dueCare, c => decide (c ≤ 1)
  | .justCause, c => decide (c ≤ j)
  | .notDeliberate, c => decide (c ≤ 3)
  | .anyCause, _ => true

/- K01. 우선기간이 끝난 뒤에 한 후출원. late는 만료 뒤 지난 날수, w는 회복을 허용하는 날수.
기초출원, 동일성, 서류와 수수료 등 다른 요건은 갖춘 것으로 둔다. -/
def priorityKept (j w : Nat) (s : Standard) (late cause : Nat) : Bool :=
  decide (late = 0) || (decide (late ≤ w) && s.admits j cause)

def priorityStandard : Office → Standard
  | .kr => .noRelief
  | .us => .notDeliberate
  | .ep => .dueCare
  | .jp => .notDeliberate
  | .cn => .justCause

theorem priority_lone (j w late cause : Nat) (h : 1 ≤ j) :
    lone (fun o => priorityKept j w (priorityStandard o) late cause) = true ↔
      0 < late ∧ late ≤ w ∧ cause ≤ 1 := by
  rw [lone_iff]
  simp [priorityKept, priorityStandard, Standard.admits]
  omega

theorem priority_korea (j w late cause : Nat) :
    priorityKept j w (priorityStandard .kr) late cause = true ↔ late = 0 := by
  simp [priorityKept, priorityStandard, Standard.admits]

/-- 디자인보호법 제51조의3은 같은 사정에서 2개월을 준다. -/
theorem design_act_restores (j w late cause : Nat) :
    priorityKept j w (priorityStandard .kr) late cause ≠
        priorityKept j w .justCause late cause ↔
      0 < late ∧ late ≤ w ∧ cause ≤ j := by
  by_cases a : late = 0 <;> by_cases b : late ≤ w <;> by_cases c : cause ≤ j <;>
    simp [priorityKept, priorityStandard, Standard.admits, a, b, c] <;> omega

/-- 수리관청이 상당한 주의 기준으로 회복한 우선권을 지정관청이 인정하는가.
notified는 PCT 규칙 49의3.1(g)의 부적합 통보다. -/
def receivingEffect (notified granted : Bool) : Bool := granted && !notified

def notified49ter : Office → Bool
  | .kr => true
  | _ => false

theorem restored_abroad_lost_here :
    lone (fun o => receivingEffect (notified49ter o) true) = true := by decide

/-- 의안 2222678의 기준(고의가 아닌 경우)으로 바꾼 결과. -/
theorem bill_restores (j w late cause : Nat) (h : late ≤ w) (k : cause ≤ 3) :
    priorityKept j w .notDeliberate late cause = true := by
  simp [priorityKept, Standard.admits, h, k]

/- K02. 우선권의 기초출원에는 있으나 후출원에서 빠뜨린 명세서 일부를 t일에 채우는 경우.
E는 우선기간 만료일, file은 후출원일, w는 보완기간. 후출원은 우선기간 안에 했고(file ≤ E),
보완은 그 뒤에 한다(file ≤ t). 우선기간이 남아 있으면 온전한 출원을 다시 할 수 있다고 둔다.
도면만 빠진 경우는 중국 실시세칙 제46조가 따로 정하므로 넣지 않는다. -/
def disclosureSaved (o : Office) (file E w t : Nat) (inPriority : Bool) : Bool :=
  decide (t ≤ E) ||
    match o with
    | .kr => false
    | _ => inPriority && decide (t ≤ file + w)

theorem omission_lone (file E w t : Nat) (b : Bool) (_ : file ≤ E) :
    lone (fun o => disclosureSaved o file E w t b) = true ↔
      b = true ∧ E < t ∧ t ≤ file + w := by
  rw [lone_iff]
  cases b <;> simp [disclosureSaved] <;> omega

theorem refile_in_time (o : Office) (file E w t : Nat) (b : Bool) (h : t ≤ E) :
    disclosureSaved o file E w t b = true := by simp [disclosureSaved, h]

/-- 우선기간이 지난 뒤에는 기초출원에도 없던 내용을 어느 곳에서도 출원일을 지키며 넣을 수 없다. -/
theorem absent_from_priority (o : Office) (file E w t : Nat) (h : E < t) :
    disclosureSaved o file E w t false = false := by
  cases o <;> simp [disclosureSaved] <;> omega

/- K03. 특허제품을 만드는 데 쓰이는 부품의 공급. 직접침해가 국내에서 일어난다고 둔다.
only 다른 실용적 용도가 없음, core 발명의 핵심에 관한 요소, common 널리 유통되는 범용품,
aware 특허와 침해 용도를 앎, urged 침해를 적극 유도함.
한국은 특허법이 침해로 보는 범위, 곧 금지를 청구할 수 있는 범위만 옮겼다. 민법 제760조제3항의
방조자 손해배상은 넣지 않았다. 유럽은 통합특허법원협정 제26조다. 이 조문은 특허를 알았는지가 아니라
부품이 발명의 실시에 알맞고 그렇게 쓰일 것을 알았거나 알 수 있었는지를 묻는다.
다른 용도가 없는 부품이면 이 요건은 채워진 것으로 둔다. -/
structure Part where
  only : Bool
  core : Bool
  common : Bool
  aware : Bool
  urged : Bool
  deriving DecidableEq, Repr

def supplyLiable : Office → Part → Bool
  | .kr, p => p.only
  | .us, p => (p.urged && p.aware) || (p.core && p.aware && p.only)
  | .ep, p => p.core && (p.aware || p.only) && (!p.common || p.urged)
  | .jp, p => p.only || (p.core && !p.common && p.aware)
  | .cn, p => (p.only && p.aware) || (p.urged && p.aware)

theorem supply_lone (p : Part) :
    lone (fun o => supplyLiable o p) = true ↔
      p.only = false ∧ p.core = true ∧ p.common = false ∧ p.aware = true ∧ p.urged = true := by
  rcases p with ⟨a, b, c, d, e⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

/-- 한국의 판정은 공급자가 무엇을 알고 무엇을 의도했는지에 따라 달라지지 않는다. -/
theorem korea_ignores_intent (p : Part) (a u : Bool) :
    supplyLiable .kr p = supplyLiable .kr { p with aware := a, urged := u } := rfl

/-- 반대 방향의 대조. 다른 용도가 없는 부품이면 한국과 일본은 특허를 알았는지를 묻지 않고,
미국과 중국은 묻는다. -/
theorem exclusive_part_unaware (b c u : Bool) :
    supplyLiable .kr ⟨true, b, c, false, u⟩ = true ∧
    supplyLiable .jp ⟨true, b, c, false, u⟩ = true ∧
    supplyLiable .us ⟨true, b, c, false, u⟩ = false ∧
    supplyLiable .cn ⟨true, b, c, false, u⟩ = false := by
  cases b <;> cases c <;> cases u <;> decide

/-- 정비안. 일본 특허법 제101조의 전용품과 제2호 유형을 그대로 옮긴 조건이다. -/
def supplyRepaired (p : Part) : Bool := p.only || (p.core && !p.common && p.aware)

/-- 정비안이 새로 침해로 보는 경우. 네 곳이 일치한 경우가 여기에 들어가고 종전 침해는 남는다. -/
theorem supply_repair (p : Part) :
    (supplyRepaired p ≠ supplyLiable .kr p ↔
      p.only = false ∧ p.core = true ∧ p.common = false ∧ p.aware = true) ∧
    (lone (fun o => supplyLiable o p) = true → supplyRepaired p = true) ∧
    (supplyLiable .kr p = true → supplyRepaired p = true) := by
  rcases p with ⟨a, b, c, d, e⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

/- K04. 통상실시권을 준 뒤 특허가 양도된 경우. before 실시권이 양도보다 먼저 생김, registered 양도보다 먼저
등록됨, exempt 제118조제2항이 등록을 요구하지 않는 실시권, known 양수인이 실시권을 알고 양수함.
유럽 열은 독일이다. EPC 체약국마다 규칙이 다르므로 양수인이 알았는지를 묻는 영국과 스페인을 따로 둔다. -/
def licenceHolds : Office → (before registered exempt : Bool) → Bool
  | .kr, b, r, x => b && (r || x)
  | _, b, _, _ => b

/-- 영국 특허법 제33조, 스페인 특허법 제79조제2항. -/
def noticeLicenceHolds (before registered known : Bool) : Bool := before && (registered || known)

theorem licence_lone (b r x : Bool) :
    lone (fun o => licenceHolds o b r x) = true ↔ b = true ∧ r = false ∧ x = false := by
  cases b <;> cases r <;> cases x <;> decide

theorem registered_licence_agrees (o : Office) (b x : Bool) :
    licenceHolds o b true x = licenceHolds .kr b true x := by
  cases o <;> cases b <;> cases x <;> rfl

/-- 양수인이 실시권을 알고 산 경우에는 영국과 스페인도 네 곳과 결론이 같다. 한국은 이때에도 등록을 요구한다. -/
theorem known_licence (o : Office) (b r : Bool) (h : o ≠ .kr) :
    noticeLicenceHolds b r true = licenceHolds o b r false ∧
    (noticeLicenceHolds b r true ≠ licenceHolds .kr b r false ↔ b = true ∧ r = false) := by
  cases o <;> cases b <;> cases r <;> simp_all [noticeLicenceHolds, licenceHolds]

/-- 모르고 산 경우에는 영국과 스페인도 한국처럼 등록되지 않은 실시권을 인정하지 않는다. -/
theorem unaware_buyer (b r : Bool) :
    noticeLicenceHolds b r false = licenceHolds .kr b r false := by
  cases b <;> cases r <;> rfl

/- K05. 정정에 필요한 동의. e는 전용실시권자와 질권자의 동의(없으면 참),
l은 동의를 받아야 하는 통상실시권자마다 동의했는지를 적은 목록이다. 제136조제8항이 드는 세 유형
(제100조제4항, 제102조제1항, 발명진흥법 제10조제1항)만 넣는다. 이 항이 등록 여부를 가리지 않으므로
등록은 입력에 두지 않는다. 무효심판을 청구한 동의권자가 없는 경우만 본다.
pending은 무효 절차가 진행 중인지다. 중국은 그 절차 안에서만, 청구범위만 고칠 수 있다. -/
def mayCorrect : Office → (pending e : Bool) → List Bool → Bool
  | .kr, _, e, l => e && l.all id
  | .jp, _, e, _ => e
  | .cn, p, _, _ => p
  | _, _, _, _ => true

theorem correction_lone (p e : Bool) (l : List Bool) :
    lone (fun o => mayCorrect o p e l) = true ↔ p = true ∧ e = true ∧ false ∈ l := by
  rw [lone_iff]
  cases p <;> cases e <;> simp [mayCorrect]

/-- 실시권자가 늘어도 정정할 수 있는 경우가 늘지는 않는다. 한 사람의 거절이면 막힌다. -/
theorem licence_only_narrows (p e c : Bool) (l : List Bool) :
    (mayCorrect .kr p e (c :: l) = true → mayCorrect .kr p e l = true) ∧
    mayCorrect .kr p e (false :: l) = false := by
  cases e <;> cases c <;> simp [mayCorrect]

theorem japan_ignores_licensees (p e : Bool) (l m : List Bool) :
    mayCorrect .jp p e l = mayCorrect .jp p e m := rfl

/-- 두 조문의 문언을 나란히 놓은 결과. 등록하지 않은 통상실시권자는 양수인에게 실시권을
주장하지 못하지만 정정은 막을 수 있다. -/
theorem unregistered_yet_veto (p : Bool) :
    licenceHolds .kr true false false = false ∧ mayCorrect .kr p true [false] = false := by
  cases p <;> decide

/-- 의안 2223731의 부칙 제3조까지 반영한 정정 요건. had는 시행 전에 통상실시권자가 있었던 특허인지다.
부칙은 사람이 아니라 특허를 기준으로 종전 규정을 남긴다. -/
def billCorrect (had e : Bool) (l : List Bool) : Bool := if had then e && l.all id else e

/-- 포기의 동의를 정한 제119조는 같은 의안이 고치지 않는다. 동의할 사람은 지금의 정정과 같다. -/
def mayAbandon (e : Bool) (l : List Bool) : Bool := e && l.all id

/-- 시행 뒤에 들어온 실시권자가 정정을 막을 수 있는지가 그 특허에 옛 실시권이 있었는지에 따라 갈린다. -/
theorem newcomer_veto_depends_on_patent (e : Bool) (l : List Bool) :
    billCorrect true e l ≠ billCorrect false e l ↔ e = true ∧ false ∈ l := by
  cases e <;> simp [billCorrect]

theorem bill_same_as_japan (p e : Bool) (l : List Bool) :
    billCorrect false e l = mayCorrect .jp p e l := rfl

/-- 의안대로 바뀐 뒤 같은 청구항을 정정으로 지우는 길과 포기하는 길의 차이. -/
theorem delete_or_abandon (e : Bool) (l : List Bool) :
    billCorrect false e l ≠ mayAbandon e l ↔ e = true ∧ false ∈ l := by
  cases e <;> simp [billCorrect, mayAbandon]

/-- 제136조제8항 단서의 두 해석. 동의권자 두 사람에 관하여 agree 동의, filed 무효심판 청구.
첫째는 동의권자 중 누구라도 청구하면 동의 요건 전부가 풀린다고 읽고,
둘째는 청구한 그 사람의 동의만 필요 없다고 읽는다. -/
def waivedForAll (a b fa fb : Bool) : Bool := (a && b) || fa || fb
def waivedForFiler (a b fa fb : Bool) : Bool := (a || fa) && (b || fb)

theorem proviso_readings (a b fa fb : Bool) :
    waivedForAll a b fa fb ≠ waivedForFiler a b fa fb ↔
      (fa = true ∧ b = false ∧ fb = false) ∨ (fb = true ∧ a = false ∧ fa = false) := by
  cases a <;> cases b <;> cases fa <;> cases fb <;> decide

/- K06. 허가에 따른 존속기간 연장. a 허가일, E 제88조에 따른 만료일, d 등록지연 연장일수,
b 출원이 막히는 기간(6개월), w 허가 뒤 출원기간(3개월). 6개월이 시작되는 날도 막힌 날로 읽었다. -/

/-- 허가를 받은 날 곧바로 신청할 때의 결과. notice는 일본 특허법 제67조의6의 사전 서면이다.
일본은 등록지연으로 늘어난 기간까지 끝나야 신청이 막히고(제67조제4항, 제67조의5제3항 단서),
6개월은 늘리기 전의 만료일부터 거꾸로 센다(제67조의6). 유럽에는 등록지연 연장이 없다. -/
def extensionOpen : Office → (notice : Bool) → (E d b a : Nat) → Bool
  | .kr, _, E, _, b, a => decide (a + b < E)
  | .jp, n, E, d, b, a => decide (a ≤ E + d) && (n || decide (a + b < E))
  | .ep, _, E, _, _, a => decide (a ≤ E)
  | _, _, E, d, _, a => decide (a ≤ E + d)

/-- 제90조제2항에 따라 t일에 연장등록출원을 할 수 있는가. -/
def mayApply (E b w a t : Nat) : Bool := decide (a ≤ t ∧ t ≤ a + w ∧ t + b < E)

/-- 허가를 받은 날 낼 수 없으면 그 뒤 어느 날에도 낼 수 없다. 위의 한국 규칙은 이 조건과 같다. -/
theorem approval_too_late (n : Bool) (E d b w a : Nat) :
    (∃ t, mayApply E b w a t = true) ↔ extensionOpen .kr n E d b a = true := by
  simp only [extensionOpen, decide_eq_true_eq]
  constructor
  · rintro ⟨t, h⟩
    simp [mayApply] at h
    omega
  · intro h
    exact ⟨a, by simp [mayApply]; omega⟩

theorem extension_lone (E d b a : Nat) :
    lone (fun o => extensionOpen o true E d b a) = true ↔ E ≤ a + b ∧ a ≤ E := by
  rw [lone_iff]
  simp [extensionOpen]
  omega

/-- 일본의 규칙에서 사전 서면이라는 선택지를 지우면 한국의 규칙이 된다. -/
theorem notice_is_the_difference (E d b a : Nat) :
    extensionOpen .jp false E d b a = extensionOpen .kr false E d b a := by
  simp [extensionOpen]
  omega

/-- 특허가 살아 있는데도 연장을 신청할 수 없는 허가일. -/
def strandedApproval (E d b a : Nat) : Bool :=
  decide (a ≤ E + d) && !extensionOpen .kr false E d b a

/-- 심사가 늦어 존속기간이 하루 더 길어지면 신청할 수 없는 허가일도 꼭 하루 늘어난다. -/
theorem delay_widens_gap (E d b a : Nat) :
    (strandedApproval E (d + 1) b a = true ↔
      strandedApproval E d b a = true ∨ a = E + d + 1) ∧
    strandedApproval E d b (E + d + 1) = false := by
  simp [strandedApproval, extensionOpen]
  omega

/-- 사전 서면을 두고, 만료일도 제89조제1항처럼 등록지연 연장까지 더한 날로 읽는 정비안. -/
def extensionRepaired (notice : Bool) (E d b a : Nat) : Bool :=
  decide (a ≤ E + d) && (notice || decide (a + b < E + d))

/-- 서면을 냈다면 막혀 있던 허가일이 모두, 그 날들만 열린다. 내지 않았다면 만료일만 뒤로 간다. -/
theorem extension_repair (E d b a : Nat) :
    extensionRepaired true E d b a =
      (extensionOpen .kr true E d b a || strandedApproval E d b a) ∧
    extensionRepaired false E d b a = extensionOpen .kr false (E + d) 0 b a := by
  constructor <;> rw [Bool.eq_iff_iff] <;>
    simp [extensionRepaired, extensionOpen, strandedApproval] <;> omega

/- K07. 등록 뒤 특허의 흠을 다투는 길. interested 이해관계인, inTime 공고 뒤 신청기간 안.
examined는 심사관이 이미 살펴 공보에 실린 문헌만으로 다투는 경우다(제132조의2제2항).
심사관의 무효심판과 등록 전 정보제공은 넣지 않는다. 유럽은 이의신청만 본다.
미국은 신청할 수 있는 사유만 보고, 개시할지를 정하는 재량은 넣지 않는다. -/
inductive Flaw where
  | document | examined | publicUse | enablement | newMatter
  deriving DecidableEq, Repr

def mayChallenge : Office → (interested inTime : Bool) → Flaw → Bool
  | .kr, i, t, f => i || (t && decide (f = .document))
  | .jp, i, t, _ => i || t
  | .us, _, t, f => t || decide (f = .document ∨ f = .examined)
  | .ep, _, t, _ => t
  | .cn, _, _, _ => true

theorem challenge_lone (f : Flaw) :
    lone (fun o => mayChallenge o false true f) = true ↔ f ≠ .document := by
  cases f <;> decide

/-- 이해관계가 없는 사람이 기간과 관계없이 다툴 수 없는 사유. -/
theorem outsider_never (f : Flaw) :
    (∀ t, mayChallenge .kr false t f = false) ↔ f ≠ .document := by
  cases f <;> decide

theorem interested_same_as_japan (t : Bool) (f : Flaw) :
    mayChallenge .kr true t f = mayChallenge .jp true t f := by
  cases t <;> cases f <;> decide

/- K08. 외국에 먼저 출원하고 조약우선권을 주장한 특허와 선사용자.
p 우선일, f 국내 출원일, s 제3자가 선의로 실시사업이나 준비를 시작한 날, y 미국 제273조의 1년.
제54조제1항은 우선일을 출원일로 볼 조문으로 제29조와 제36조만 든다. 제103조는 빠져 있다. -/
def startedBefore (cutoff s : Nat) : Bool := decide (s < cutoff)

/-- 특허권자가 그 제3자에게 특허권을 주장할 수 있는가. 한국은 제54조제1항과 제103조의 문언만
적용한 결과다. 한·중·일 특허청이 2016년에 함께 만든 비교표는 우선일이 기준이라고 적었다(아래 koreaByPriority). -/
def patentPrevails : Office → (y p f s : Nat) → Bool
  | .kr, _, _, f, s => !startedBefore f s
  | .us, y, p, _, s => !decide (s + y ≤ p)
  | _, _, p, _, s => !startedBefore p s

/-- 문언만 적용하면 우선일부터 국내 출원일 전까지 시작한 사람에게 한국에서만 특허권을 주장하지 못한다. -/
theorem interval_user_lone (y p f s : Nat) (h : 0 < y) :
    lone (fun o => patentPrevails o y p f s) = true ↔ p ≤ s ∧ s < f := by
  rw [lone_iff]
  simp [patentPrevails, startedBefore]
  omega

/-- 국내우선권은 제55조제3항이 제103조를 열거하므로 선출원일이 기준이 된다. -/
def priorUseCutoff (firstFiledHere : Bool) (p f : Nat) : Nat := if firstFiledHere then p else f

theorem first_office_changes_right (p f s : Nat) (h : p ≤ f) :
    startedBefore (priorUseCutoff true p f) s ≠ startedBefore (priorUseCutoff false p f) s ↔
      p ≤ s ∧ s < f := by
  by_cases a : s < p <;> by_cases b : s < f <;>
    simp [startedBefore, priorUseCutoff, a, b] <;> omega

/-- 우선일부터 후출원일까지의 행위로는 제3자의 권리가 생기지 않는다고 읽은 결과.
파리협약 제4조B와 한·중·일 특허청의 비교표가 이 결론이다. -/
def koreaByPriority (p f s : Nat) : Bool := patentPrevails .kr 0 p f s || decide (p ≤ s ∧ s < f)

theorem priority_reading_closes_gap (y p f s : Nat) (h : p ≤ f) :
    koreaByPriority p f s = patentPrevails .jp y p f s := by
  by_cases a : s < p <;> by_cases b : s < f <;>
    simp [koreaByPriority, patentPrevails, startedBefore, a, b] <;> omega

/- K09. PCT 국내단계 번역문 기한을 놓친 경우. 유럽의 절차속행은 사정을 묻지 않고 수수료를 받는다.
다섯 곳 어디에도 '정당한 사유'를 쓰는 기준이 없어 그 상한 j는 결과에 영향을 주지 않는다. -/
def entryStandard : Office → Standard
  | .kr => .noRelief
  | .us => .notDeliberate
  | .ep => .anyCause
  | .jp => .notDeliberate
  | .cn => .forceMajeure

def entryKept (o : Office) (missed : Bool) (cause : Nat) : Bool :=
  !missed || (entryStandard o).admits 1 cause

/-- 불가항력도 고의도 아닌 사정이면 한국과 중국만 구제하지 않는다. -/
theorem entry_ordinary (c : Nat) (h : 1 ≤ c) (k : c ≤ 3) :
    entryKept .kr true c = false ∧ entryKept .cn true c = false ∧
    entryKept .us true c = true ∧ entryKept .ep true c = true ∧
    entryKept .jp true c = true := by
  simp [entryKept, entryStandard, Standard.admits]
  omega

/-- 불가항력으로 놓친 경우까지 구제하지 않는 곳은 한국뿐이다. -/
theorem entry_lone (c : Nat) (m : Bool) :
    lone (fun o => entryKept o m c) = true ↔ m = true ∧ c = 0 := by
  rw [lone_iff]
  cases m <;> simp [entryKept, entryStandard, Standard.admits]
  omega

/- K10. 확정된 심결 뒤 다시 다투는 경우. same 같은 사실과 증거, party 앞 사건의 당사자·참가인,
could 앞 사건에서 주장할 수 있었던 새 사유. 유럽특허조약에는 제3자를 막는 조문이 없다.
미국 특허청이 이미 살핀 문헌이나 주장이라는 이유로 신청을 물리치는 재량(제325조(d))은 넣지 않는다. -/
def mayRetry : Office → (same party could : Bool) → Bool
  | .kr, s, _, _ => !s
  | .cn, s, _, _ => !s
  | .jp, s, p, _ => !(s && p)
  | .us, s, p, c => !(p && (s || c))
  | .ep, _, _, _ => true

theorem outsider_split (c : Bool) :
    mayRetry .kr true false c = false ∧ mayRetry .cn true false c = false ∧
    mayRetry .us true false c = true ∧ mayRetry .ep true false c = true ∧
    mayRetry .jp true false c = true := by cases c <;> decide

theorem retry_korea_japan (s p c : Bool) :
    mayRetry .kr s p c ≠ mayRetry .jp s p c ↔ s = true ∧ p = false := by
  cases s <;> cases p <;> cases c <;> decide

/- K11. 컴퓨터프로그램 발명의 무단 제공. online 전송으로 제공, aware 침해를 앎.
한국 특허법은 매체에 저장된 프로그램 청구항과 방법 청구항이 모두 있다고 둔다. -/
inductive Statute where
  | patentKr | patentJp | designKr | trademarkKr
  deriving DecidableEq, Repr

/-- 전기통신회선을 통한 제공이 실시나 사용의 행위로 적혀 있는가.
일본 특허법 제2조제3항, 디자인보호법 제2조제7호나목, 상표법 제2조제1항제11호나목. -/
def transmissionListed : Statute → Bool
  | .patentKr => false
  | .patentJp | .designKr | .trademarkKr => true

/-- 매체로 넘기면 양도다. 전송이 적혀 있지 않으면 침해임을 알고 한 청약만 남는다. -/
def supplyCovered (s : Statute) (online aware : Bool) : Bool :=
  !online || transmissionListed s || aware

theorem delivery_matters (a : Bool) :
    supplyCovered .patentKr false a ≠ supplyCovered .patentKr true a ↔ a = false := by
  cases a <;> decide

/-- 한국 특허법의 결론이 다른 세 법률과 달라지는 경우. 전송이 적혀 있는지만으로 정해진다. -/
theorem listing_decides (s : Statute) (o a : Bool) :
    supplyCovered .patentKr o a ≠ supplyCovered s o a ↔
      transmissionListed s = true ∧ o = true ∧ a = false := by
  cases s <;> cases o <;> cases a <;> decide

/- K12. 권리자의 뜻에 반한 공개(0개월) 뒤 p개월에 외국 첫 출원, f개월에 우선권을 주장한 후출원.
모든 곳에서 예외 사유로 삼는 공개를 골라 기간을 세는 날만 비교한다. -/
def graceKept : Office → (p f : Nat) → Bool
  | .kr, _, f => decide (f ≤ 12)
  | .jp, _, f => decide (f ≤ 12)
  | .us, p, _ => decide (p ≤ 12)
  | .ep, _, f => decide (f ≤ 6)
  | .cn, p, _ => decide (p ≤ 6)

theorem grace_split (p f : Nat) (h : p ≤ 6) (k : 12 < f) :
    graceKept .us p f = true ∧ graceKept .cn p f = true ∧
    graceKept .kr p f = false ∧ graceKept .jp p f = false ∧ graceKept .ep p f = false := by
  simp [graceKept]
  omega

/-- 국내우선권은 제55조제3항이 제30조제1항을 열거하므로 선출원일로 센다. -/
def graceKr (firstFiledHere : Bool) (p f : Nat) : Bool :=
  decide ((if firstFiledHere then p else f) ≤ 12)

theorem first_office_changes_grace (p f : Nat) (h : p ≤ f) :
    graceKr true p f ≠ graceKr false p f ↔ p ≤ 12 ∧ 12 < f := by
  by_cases a : p ≤ 12 <;> by_cases b : f ≤ 12 <;> simp [graceKr, a, b] <;> omega

/- K13. 한국에서 놓친 기한과 구제 기준. correction은 보정명령에서 정한 기간이다.
등록 뒤의 특허료는 추가납부기간이 끝난 뒤 3개월 안(annuitySoon)과 그 뒤 1년까지(annuityLate)를 나눈다.
from2027은 2027년 3월 16일 시행 법률을 적용하는지를 뜻한다.
기한이 지난 뒤에 되살리는 조문만 비교한다. 제23조제2항과 제24조에 따른 절차의 중지처럼
기간의 진행을 멈추는 규정은 넣지 않는다. -/
inductive Step where
  | priority | priorityPaper | examination | claims | foreignText | entry | agent
  | reexamination | appeal | correction | grantFee | annuitySoon | annuityLate
  deriving DecidableEq, Repr

def koreaStandard (from2027 : Bool) : Step → Standard
  | .examination | .reexamination | .correction => .justCause
  | .appeal => .dueCare
  | .grantFee | .annuityLate => if from2027 then .notDeliberate else .justCause
  | .annuitySoon => if from2027 then .notDeliberate else .anyCause
  | _ => .noRelief

/-- 일본에 대응하는 기한이 있고 그 구제 조문을 확인한 경우만 적는다. 우선권 증명서류, 외국어 서면의
번역문, 국제출원의 특허관리인은 일본 특허청이 먼저 통지하고 기간을 한 번 더 준다.
여기에는 그 기간까지 놓친 뒤의 기준을 적었다. -/
def japanStandard : Step → Option Standard
  | .priority | .examination | .foreignText | .entry | .agent | .annuitySoon | .annuityLate =>
      some .notDeliberate
  | .priorityPaper | .appeal | .grantFee => some .dueCare
  | .claims | .reexamination | .correction => none

def allSteps : List Step :=
  [.priority, .priorityPaper, .examination, .claims, .foreignText, .entry, .agent,
   .reexamination, .appeal, .correction, .grantFee, .annuitySoon, .annuityLate]

theorem steps_listed (s : Step) : s ∈ allSteps := by cases s <;> decide

theorem japan_unmatched (s : Step) :
    japanStandard s = none ↔ s = .claims ∨ s = .reexamination ∨ s = .correction := by
  cases s <;> decide

/-- 한국은 개정 전후 모두 네 가지 기준을 쓰고, 일본은 대응하는 기한에 두 가지를 쓴다. -/
theorem standards_in_use :
    ((allSteps.map (koreaStandard false)).eraseDups.length = 4) ∧
    ((allSteps.map (koreaStandard true)).eraseDups.length = 4) ∧
    ((allSteps.filterMap japanStandard).eraseDups.length = 2) := by decide

/-- 모두 출원이 취하된 것으로 보는 기한인데, 같은 사정으로 심사청구만 되살아난다. -/
theorem same_cause_different_deadline (b : Bool) (j c : Nat) (h : c ≤ j) :
    (koreaStandard b .examination).admits j c = true ∧
    (koreaStandard b .claims).admits j c = false ∧
    (koreaStandard b .foreignText).admits j c = false ∧
    (koreaStandard b .entry).admits j c = false ∧
    (koreaStandard b .agent).admits j c = false := by
  simp [koreaStandard, Standard.admits, h]

/-- 같은 거절결정에 대한 재심사청구와 심판청구. -/
theorem refusal_two_routes (b : Bool) (j c : Nat) (h : 1 ≤ j) :
    (koreaStandard b .reexamination).admits j c ≠ (koreaStandard b .appeal).admits j c ↔
      1 < c ∧ c ≤ j := by
  by_cases x : c ≤ j <;> by_cases y : c ≤ 1 <;>
    simp [koreaStandard, Standard.admits, x, y] <;> omega

/-- 두 경로의 기준은 '정당한 사유'를 종전 기준과 똑같이 읽을 때에만 같다.
2021년 개정이 요건을 조금이라도 넓혔다면 두 경로는 갈린다. -/
theorem routes_agree_iff_unrelaxed (b : Bool) (j : Nat) (h : 1 ≤ j) :
    (∀ c, (koreaStandard b .reexamination).admits j c = (koreaStandard b .appeal).admits j c) ↔
      j = 1 := by
  constructor
  · intro same
    have two := same 2
    simp [koreaStandard, Standard.admits] at two
    omega
  · rintro rfl c
    simp [koreaStandard, Standard.admits]

/-- 단순한 부주의로 놓쳤다면 특허권은 3개월 안에 회복되지만 심사청구 기간은 회복되지 않는다.
2027년 시행 법률의 적용 여부와 무관하다. -/
theorem fee_overtakes_examination (b : Bool) (j : Nat) (h : j ≤ 2) :
    (koreaStandard b .annuitySoon).admits j 3 = true ∧
    (koreaStandard b .examination).admits j 3 = false := by
  cases b <;> simp [koreaStandard, Standard.admits] <;> omega

/-- 2027년 시행 법률이 바꾸는 범위. 1년까지는 부주의를 새로 받아 주고,
3개월 안에는 고의로 내지 않은 경우를 뺀다. -/
theorem fee_amendment (j c : Nat) (h : j ≤ 3) :
    ((koreaStandard false .annuityLate).admits j c ≠ (koreaStandard true .annuityLate).admits j c ↔
      j < c ∧ c ≤ 3) ∧
    ((koreaStandard false .annuitySoon).admits j c ≠ (koreaStandard true .annuitySoon).admits j c ↔
      3 < c) := by
  by_cases x : c ≤ j <;> by_cases y : c ≤ 3 <;>
    simp [koreaStandard, Standard.admits, x, y] <;> omega

/-- 디자인보호법 제51조제5항은 우선권 증명서류에도 정당한 사유를 인정한다. -/
theorem design_paper_relief (b : Bool) (j c : Nat) :
    (koreaStandard b .priorityPaper).admits j c ≠ Standard.justCause.admits j c ↔ c ≤ j := by
  by_cases x : c ≤ j <;> simp [koreaStandard, Standard.admits, x]

/- K14. 소멸이나 취하 뒤에 시작한 선의의 실시자. lost 소멸·취하일, back 회복일, s 실시를 시작한 날.
출원 전부터 실시한 선사용자는 별도이므로 lost 뒤에 시작한 사람만 본다. -/
inductive Revival where
  | fee | retrial | examination | reexamination
  deriving DecidableEq, Repr

def protectsKr : Revival → Bool
  | .fee | .retrial => true
  | .examination | .reexamination => false

def userSafe (rule : Bool) (lost back s : Nat) : Bool := rule && decide (lost < s ∧ s < back)

theorem revived_without_shield (r : Revival) :
    protectsKr r = false ↔ r = .examination ∨ r = .reexamination := by cases r <;> decide

/-- 회복의 원인을 나누지 않고 선의의 실시자를 보호하는 규칙과의 차이.
일본은 심사청구로 되살아난 출원에도 같은 보호를 둔다(특허법 제48조의3제8항). -/
theorem shield_difference (r : Revival) (lost back s : Nat) :
    userSafe (protectsKr r) lost back s ≠ userSafe true lost back s ↔
      (r = .examination ∨ r = .reexamination) ∧ lost < s ∧ s < back := by
  cases r <;> simp [userSafe, protectsKr]

/- K15. 직무발명의 승계. agreed 사전 승계 규정, reported 제12조의 완성 통지,
declined 기간 안의 불승계 통지, rival 종업원에게서 다시 양수한 제3자가 먼저 출원함.
제3자가 이중양도에 적극 가담한 경우는 넣지 않는다. 그 양도는 민법 제103조에 따라 무효다. -/
def succeedsLiteral (agreed reported declined : Bool) : Bool := agreed && reported && !declined
def succeedsPurposive (agreed _reported declined : Bool) : Bool := agreed && !declined
/-- 일본 특허법 제35조제3항. 권리는 발생한 때부터 사용자에게 귀속한다. -/
def belongsJapan (agreed : Bool) : Bool := agreed

/-- 문언대로 읽으면 통지의무를 지킨 종업원은 권리를 넘기고 어긴 종업원은 그대로 가진다.
대법원 2011다77313 판결은 개정 전 조문에서 통지가 없었던 경우에도 사용자가 발명을 알고
승계 의사를 문서로 알리면 승계한다고 보았다. 문언대로 읽기는 이 판결의 취지와 맞지 않는다. -/
theorem silence_keeps_title :
    succeedsLiteral true true false = true ∧ succeedsLiteral true false false = false := by decide

theorem succession_readings (a r d : Bool) :
    succeedsLiteral a r d ≠ succeedsPurposive a r d ↔ a = true ∧ r = false ∧ d = false := by
  cases a <;> cases r <;> cases d <;> decide

/-- 특허법 제38조제1항. 출원 전 승계는 먼저 출원한 제3자에게 대항하지 못한다. -/
def beatsRival (succeeds rival : Bool) : Bool := succeeds && !rival

/-- 취지에 맞추어 읽더라도 남는 차이. 승계를 미리 정해 두었어도 제3자가 먼저 출원하면
한국의 사용자는 밀리고, 일본에서는 밀리지 않는다. -/
theorem race_remains (a r d x : Bool) :
    beatsRival (succeedsPurposive a r d) x ≠ belongsJapan a ↔ a = true ∧ (d = true ∨ x = true) := by
  cases a <;> cases r <;> cases d <;> cases x <;> decide

/-- 불승계를 알릴 수 있는 기간은 통지를 받은 날부터 센다. 통지가 없으면 끝나는 날도 없다. -/
def declineOpen (reportedOn : Option Nat) (len now : Nat) : Bool :=
  match reportedOn with
  | none => true
  | some r => decide (now ≤ r + len)

theorem never_settles (len now : Nat) : declineOpen none len now = true := rfl

theorem settles_once_reported (r len now : Nat) (h : r + len < now) :
    declineOpen (some r) len now = false := by
  simp [declineOpen]; omega

/- K16. 공공연구기관이 포기한 등록특허를 발명자가 양수하는 경우.
D 발명진흥법 제16조의2제5항이 양도된 것으로 보는 날, R 이전등록일. -/
def ownerByPromotionAct (D t : Nat) : Bool := decide (D ≤ t)
def ownerByPatentAct (R : Option Nat) (t : Nat) : Bool :=
  match R with
  | none => false
  | some r => decide (r ≤ t)

theorem owner_conflict (D R t : Nat) (h : D ≤ R) :
    ownerByPromotionAct D t ≠ ownerByPatentAct (some R) t ↔ D ≤ t ∧ t < R := by
  by_cases a : D ≤ t <;> by_cases b : R ≤ t <;>
    simp [ownerByPromotionAct, ownerByPatentAct, a, b] <;> omega

theorem conflict_without_end (D t : Nat) (h : D ≤ t) :
    ownerByPromotionAct D t = true ∧ ownerByPatentAct none t = false := by
  simp [ownerByPromotionAct, ownerByPatentAct, h]

/- K17. 무권리자 출원의 결말과 정당한 권리자의 새 출원. 그 새 출원이 앞선 출원일을 얻는지를 본다.
voided는 등록된 뒤 무효심결이 확정된 경우이고, 이유가 무권리인 것과 다른 것인 것을 나눈다.
등록특허의 이전청구는 따로 있다. -/
inductive Ending where
  | refusedNoTitle | refusedOther | withdrawn | pending | voidedNoTitle | voidedOther
  deriving DecidableEq, Repr

def Ending.granted : Ending → Bool
  | .voidedNoTitle | .voidedOther => true
  | _ => false

def backdatedKr : Ending → (inTime : Bool) → Bool
  | .refusedNoTitle, t => t
  | .voidedNoTitle, t => t
  | _, _ => false

/-- 유럽특허조약 제61조제1항(b). 권리자를 확정한 재판이 있고 기간을 지킨 경우. 등록된 뒤에는 쓸 수 없다. -/
def backdatedEp (e : Ending) (judgment inTime : Bool) : Bool := !e.granted && judgment && inTime

theorem ending_decides (e : Ending) :
    backdatedKr e true = false ↔
      e = .refusedOther ∨ e = .withdrawn ∨ e = .pending ∨ e = .voidedOther := by
  cases e <;> decide

/-- 거절된 것은 같은데 거절이유가 무엇이었는지에 따라 정당한 권리자의 출원일이 달라진다. -/
theorem refusal_ground_matters :
    backdatedKr .refusedNoTitle true = true ∧ backdatedKr .refusedOther true = false := by decide

theorem epc_ending_irrelevant (e f : Ending) (j t : Bool)
    (h : e.granted = false) (k : f.granted = false) : backdatedEp e j t = backdatedEp f j t := by
  simp [backdatedEp, h, k]

/- K18. 심사관의 직권보정. proper 제47조제2항의 범위 안이고 명백한 잘못을 고침,
objected 특허료를 내기 전에 의견서를 냄, settled 제6항에 해당한다고 본 심결이나 판결이 확정됨,
asked 공보의 정정이 의뢰됨. 요약서만 고친 경우는 뺀다. -/
def editTakesEffect (proper objected : Bool) : Bool := proper && !objected
/-- 공보에 심사관이 고친 문언이 남아 있는가. 의견서가 없으면 고친 대로 등록되고 공고된다.
그 뒤의 정정은 확정된 심결이나 판결에 근거하여 특허권자가 의뢰할 수 있다(심사기준).
공보발행업무 취급규정 제12조와 제13조는 의뢰할 사람을 한정하지 않는다. -/
def editPrinted (proper objected settled asked : Bool) : Bool :=
  !objected && (proper || !(settled && asked))
/-- 특허결정까지 취소된 것으로 본다고 적은 것은 제4항뿐이다. -/
def grantReopened (objected : Bool) : Bool := objected

theorem printed_but_void (p o s a : Bool) :
    (editPrinted p o s a = true ∧ editTakesEffect p o = false) ↔
      p = false ∧ o = false ∧ (s = false ∨ a = false) := by
  cases p <;> cases o <;> cases s <;> cases a <;> decide

/-- 잘못된 직권보정은 의견서를 냈든 내지 않았든 효력이 없지만 특허결정의 운명은 갈린다. -/
theorem same_nullity_two_fates :
    editTakesEffect false true = false ∧ editTakesEffect false false = false ∧
    grantReopened true = true ∧ grantReopened false = false := by decide

/- K19. 같은 특허와 같은 제품에 대한 권리범위확인심판과 침해소송. 심판이 적법하게 청구된 경우만 본다.
특허권 소진처럼 침해소송에서만 항변이 되는 사정(대법원 2010후289 판결)은 넣지 않는다.
inScope 문언상 범위에 속함, known 특허발명 자체가 공지기술, free 제품이 자유실시기술,
obvious 특허발명에 진보성이 없음이 명백함. free는 두 절차에서 모두 항변이 된다. -/
def scopeTrial (inScope known free _obvious : Bool) : Bool := inScope && !known && !free
def infringementSuit (inScope known free obvious : Bool) : Bool :=
  inScope && !known && !free && !obvious

theorem trial_suit_difference (i k f o : Bool) :
    scopeTrial i k f o ≠ infringementSuit i k f o ↔
      i = true ∧ k = false ∧ f = false ∧ o = true := by
  cases i <;> cases k <;> cases f <;> cases o <;> decide

theorem trial_blind_to_obviousness (i k f : Bool) :
    scopeTrial i k f true = scopeTrial i k f false := rfl

/- K20. 전용 부품의 수출. only 특허제품의 생산에만 씀, made 국내에서 부품을 생산·양도하는 등
전부터 적혀 있던 행위도 함, exported 부품을 수출함, home 그 부품으로 하는 생산이 국내 생산으로 평가됨.
listed는 행위 목록에 수출이 있는지다. 대법원 2019다222782 판결처럼 국외에서 마무리하는 조립이 사소하여
국내 생산으로 보는 경우는 home에 들어간다. -/
def actListed (listed made exported : Bool) : Bool := made || (listed && exported)
/-- 대법원 2014다42110 판결처럼 생산을 국내 생산으로 읽는 경우. -/
def partHome (listed only made exported home : Bool) : Bool :=
  actListed listed made exported && only && home
/-- 국외 생산에 쓰이는 전용 부품도 포함하여 읽는 경우. -/
def partAnywhere (listed only made exported _home : Bool) : Bool :=
  actListed listed made exported && only

/-- 생산을 국내 생산으로 읽으면 '수출'은 부품을 만들거나 팔지는 않고 수출만 하는데
그 부품으로 하는 생산이 국내 생산으로 평가되는 경우에만 결론을 바꾼다. -/
theorem export_word_exact (only made exported home : Bool) :
    partHome true only made exported home ≠ partHome false only made exported home ↔
      only = true ∧ made = false ∧ exported = true ∧ home = true := by
  cases only <;> cases made <;> cases exported <;> cases home <;> decide

theorem export_word_idle (only made exported : Bool) :
    partHome true only made exported false = partHome false only made exported false := by
  cases only <;> cases made <;> cases exported <;> decide

theorem export_readings (only made exported home : Bool) :
    partHome true only made exported home ≠ partAnywhere true only made exported home ↔
      only = true ∧ home = false ∧ (made = true ∨ exported = true) := by
  cases only <;> cases made <;> cases exported <;> cases home <;> decide

/- K21. 각하된 보정과 재심사. 보정이 각하된 뒤 출원인이 어떤 문안을 쓸 수 있는지를 한 출원 안에서만 본다.
retried 거절결정을 받고 문안을 다시 보정하여 재심사를 청구함, ok 그 보정이 끝내 받아들여짐,
wrong 처음 각하가 잘못이었음. 각하를 다툴 수 있는 곳에서는 다툰다고 둔다.
다시 낸 보정의 적법 여부는 어느 법에서나 같다고 둔다. 분할출원으로 따로 심사받는 길은 넣지 않는다. -/
inductive Draft where
  | before | first | second
  deriving DecidableEq, Repr

/-- 처음 각하가 잘못이었으면 그 보정의 문안으로, 아니면 보정 전 문안으로 돌아간다. -/
def restored (wrong : Bool) : Draft := if wrong then .first else .before

/-- 특허법. 재심사를 청구하면 그 전에 한 각하결정은 심판에서 다툴 수 없다(제51조제3항).
d는 재심사를 청구하면서 낸 문안이고, 결과는 심사나 심판의 대상이 되는 문안이다. -/
def basisPatent (d : Draft) (retried ok wrong : Bool) : Draft :=
  if retried then (if ok then d else .before) else restored wrong

/-- 디자인보호법, 그리고 상표법에서 출원공고결정 전에 한 보정. 등록 여부를 결정하기 전에 각하부터 다툰다.
각하가 잘못이었으면 그 문안으로 심사받고, 옳았으면 재심사를 청구하면서 문안을 다시 고칠 수 있다.
되살린 문안으로 심사받는 데까지만 본다. 그 뒤에 다시 거절되어 문안을 더 고치는 경우는 넣지 않는다. -/
def basisBeforeDecision (d : Draft) (retried ok wrong : Bool) : Draft :=
  if wrong then .first else if retried && ok then d else .before

/-- 상표법에서 출원공고결정 뒤에 한 보정. 각하는 거절결정에 대한 심판에서만 다투지만(제42조제5항)
재심사를 청구했다고 빠지지는 않는다. -/
def basisOnAppeal (d : Draft) (retried ok wrong : Bool) : Draft :=
  if retried && ok then d else restored wrong

theorem retry_difference (d : Draft) (r o w : Bool) :
    basisPatent d r o w ≠ basisOnAppeal d r o w ↔ r = true ∧ o = false ∧ w = true := by
  cases d <;> cases r <;> cases o <;> cases w <;> decide

/-- 결정 전에 각하를 다툴 수 있으면 다시 낸 보정이 받아들여진 때에도 결과가 다르다. -/
theorem early_challenge_difference (d : Draft) (r o w : Bool) :
    basisPatent d r o w ≠ basisBeforeDecision d r o w ↔
      r = true ∧ w = true ∧ (o = false ∨ d ≠ .first) := by
  cases d <;> cases r <;> cases o <;> cases w <;> decide

/-- 심판으로 가든 재심사로 가든 특허법의 한 길로는 디자인보호법이나 상표법과 늘 같은 결과를 얻지 못한다. -/
theorem no_single_route :
    (¬ ∃ r, ∀ o w, basisPatent .second r o w = basisBeforeDecision .second true o w) ∧
    ¬ ∃ r, ∀ o w, basisPatent .second r o w = basisOnAppeal .second true o w := by decide

/-- 각하된 문안을 그대로 다시 내면 새 각하결정을 다툴 수 있어 바로 심판을 청구한 것과 같아진다.
같은 문안이므로 두 각하의 당부는 같다고 둔다. -/
theorem same_text_keeps_challenge (w : Bool) : basisPatent .first true w w = restored w := by
  cases w <;> decide

/- K22. 특허를 다투는 절차와 정정심판. c 특허취소신청, i 무효심판(정정무효심판도 같다)이 있는 자리.
absent 없음, board 심판원, suit 특허법원의 변론종결 전, closed 변론종결 뒤 확정 전, final 확정.
특허가 살아 있는 경우만 본다. 취소나 무효가 확정되면 정정심판은 할 수 없다(제136조제7항). -/
inductive Stage where
  | absent | board | suit | closed | final
  deriving DecidableEq, Repr

def Stage.running : Stage → Bool
  | .board | .suit | .closed => true
  | .absent | .final => false

/-- 특허법 제136조제2항. 제1호는 취소신청의 결정이 확정될 때까지 막되 무효심판의 소송이 있으면
변론종결까지 풀어 준다. 제2호는 무효심판이 심판원에 있는 동안만 막는다. -/
def correctionKr (c i : Stage) : Bool := (!c.running || i == .suit) && i != .board

/-- 일본 특허법 제126조제2항. 두 절차 모두 확정될 때까지 막는다. -/
def correctionJp (c i : Stage) : Bool := !c.running && !i.running

theorem correction_window_difference (c i : Stage) :
    correctionKr c i ≠ correctionJp c i ↔ i = .suit ∨ (i = .closed ∧ c.running = false) := by
  cases c <;> cases i <;> decide

/-- 변론종결이라는 끝은 취소신청이 함께 있을 때에만 있다. -/
theorem closing_needs_cancellation (c : Stage) :
    correctionKr c .closed = false ↔ c.running = true := by cases c <;> decide

def stageOn (asked closing : Nat) : Stage := if asked ≤ closing then .suit else .closed

/-- 변론종결 뒤에 확정된 정정은 재심사유가 아니다(대법원 2016후2522 전원합의체).
days는 정정심판을 청구한 날부터 정정심결이 확정되기까지 걸린 날수다. -/
def suitReflects (asked days closing : Nat) : Bool := decide (asked + days ≤ closing)

/-- 정정심판을 청구할 수는 있지만 그 소송의 결론에는 반영되지 않는 경우. -/
theorem open_without_effect (c : Stage) (a d t : Nat) :
    (correctionKr c (stageOn a t) = true ∧ suitReflects a d t = false) ↔
      t < a + d ∧ (a ≤ t ∨ c.running = false) := by
  by_cases h : a ≤ t <;> cases c <;>
    simp [correctionKr, stageOn, suitReflects, Stage.running, h]

/-- 특허를 다투는 절차. 일본에서는 특허취소신청 대신 이의신청이다. -/
inductive Attack where
  | cancellation | invalidation
  deriving DecidableEq, Repr

inductive Design where
  | koreaNow | japan | bill
  deriving DecidableEq, Repr

/-- 특허를 없애려는 이유를 심판 단계에서 통지받고 고칠 기회가 있는가. 취소신청에는 취소이유 통지가 있고
(제132조의13제2항, 제132조의3제1항), 무효심판에는 심결예고가 있어야 생긴다.
심판부가 직권으로 심리하는 이유의 통지(제159조제1항)는 넣지 않는다. -/
def noticedChance : Design → Attack → Bool
  | .koreaNow, .invalidation => false
  | _, _ => true

/-- 그 결정이나 심결에 대한 소송 중에 정정심판을 청구할 수 있는가. 의안은 제136조제2항의 시기를 고치지 않는다. -/
def courtChance (d : Design) (a : Attack) : Bool :=
  let rule := if d = .japan then correctionJp else correctionKr
  match a with
  | .cancellation => rule .suit .absent
  | .invalidation => rule .absent .suit

/-- 지금의 한국과 일본은 통지받고 고칠 기회가 없는 절차에서만 소송 중의 정정심판을 연다.
의안 제2223731호가 시행되면 무효심판에서 이 관계가 깨진다. -/
theorem court_chance_replaces_notice (d : Design) (a : Attack) :
    courtChance d a = !noticedChance d a ↔ ¬ (d = .bill ∧ a = .invalidation) := by
  cases d <;> cases a <;> decide

/-- 특허의 유효성을 다투는 절차가 있는 동안 그 절차 밖에서 청구범위를 고칠 수 있는가.
유럽의 board는 이의신청, suit는 회원국 법원의 무효소송이다. 미국은 모든 청구항을 취소하는 증명서가
나오거나 모든 청구항을 무효로 본 판결에 따른 연방순회항소법원의 명령(mandate)이 나오면 alive가 false다.
중국에서는 무효절차 밖에서 고치는 절차를 찾지 못해 없는 것으로 둔다. -/
def separateRoute (alive : Bool) (s : Stage) : Office → Bool
  | .kr => alive && correctionKr .absent s
  | .us => alive
  | .ep => alive && s != .board
  | .jp => alive && correctionJp .absent s
  | .cn => false

/-- 소송 중에는 한국, 미국, 유럽이 열고 일본과 중국이 닫는다. -/
theorem court_stage_abroad :
    separateRoute true .suit .kr = true ∧ separateRoute true .suit .us = true ∧
    separateRoute true .suit .ep = true ∧ separateRoute true .suit .jp = false ∧
    separateRoute true .suit .cn = false := by decide

/- K23. 변리사의 소송대리. 특허법원은 심결취소소송과 침해소송 항소심을 모두 맡고(법원조직법 제28조의4),
침해소송을 맡은 법원도 특허가 무효로 될 것이 명백한지를 판단할 수 있다(대법원 2010다95390 전원합의체). -/
inductive Suit where
  | ruling | infringement | infringementAppeal
  deriving DecidableEq, Repr

inductive Bench where
  | patentCourt | districtCourt
  deriving DecidableEq, Repr

inductive Question where
  | validity | scope | remedy
  deriving DecidableEq, Repr

def Suit.bench : Suit → Bench
  | .infringement => .districtCourt
  | .ruling | .infringementAppeal => .patentCourt

/-- 그 소송에서 판단할 수 있는 쟁점. 심결취소소송은 금지나 손해를 다루지 않는다. -/
def Suit.asks : Suit → Question → Bool
  | .ruling, .remedy => false
  | _, _ => true

/-- 변리사법 제8조. 대법원 2010다108104 판결은 심결취소소송으로 한정된다고 보았다. -/
def attorneyActs (s : Suit) : Bool := s == .ruling

/-- 법원과 쟁점 하나를 짝지은 기준으로는 현행 결과를 나타낼 수 없다. 특허법원이 유효성을 판단하는
두 소송에서 결과가 갈리기 때문이다. -/
theorem not_by_court_or_question :
    ¬ ∃ g : Bench → Question → Bool,
      ∀ s q, s.asks q = true → attorneyActs s = g s.bench q := by
  rintro ⟨g, h⟩
  have a : attorneyActs .ruling = g .patentCourt .validity := h .ruling .validity rfl
  have b : attorneyActs .infringementAppeal = g .patentCourt .validity :=
    h .infringementAppeal .validity rfl
  exact absurd (a.trans b.symm) (by decide)

/-- 여기서 보는 세 소송은 금지나 손해를 다투는지로 나누면 현행 결과와 같다.
금지나 손해를 다투지 않는 다른 민사소송은 넣지 않는다. -/
theorem acts_where_no_remedy (s : Suit) : attorneyActs s = !s.asks .remedy := by cases s <;> rfl

/-- 변리사가 갖춘 사정과 그 기일. trained 소송실무 교육을 마침, examined 소송대리 시험에 합격하여 등록에 부기됨,
joint 변호사가 같은 의뢰인에게서 같은 사건을 맡음, together 기일에 변호사와 함께 나감,
leave 법원이 그 법의 규정에 따라 허락함. -/
structure Standing where
  trained : Bool
  examined : Bool
  joint : Bool
  together : Bool
  leave : Bool
  deriving DecidableEq, Repr

/-- 일본 변리사법 제6조, 제6조의2. 법원이 허락하면 혼자 나갈 수 있다.
침해소송에는 회로배치에 관한 권리의 침해와 특정 부정경쟁도 들어간다(제2조제6항). 네 권리 밖의 사건은 이 둘만 본다. -/
def actsJapan (s : Suit) (a : Standing) : Bool :=
  attorneyActs s || (a.examined && a.joint && (a.together || a.leave))
/-- 의안 제2202604호. four 특허권, 실용신안권, 디자인권 또는 상표권에 관한 사건. 기일에는 늘 변호사와 함께 나간다. -/
def actsJointBill (s : Suit) (four : Bool) (a : Standing) : Bool :=
  attorneyActs s || (four && a.trained && a.joint && a.together)
/-- 의안 제2210297호. 사건의 범위와 대리인의 자격은 대법원규칙에 맡겼다. -/
def actsLeaveBill (s : Suit) (four : Bool) (a : Standing) : Bool := attorneyActs s || (four && a.leave)

/-- 일본의 시험은 연수를 마쳐야 볼 수 있다. 의안 제2202604호는 시험을 요구하지 않는 점에서 더 넓고,
일본은 네 권리 밖의 사건과 변호사 없이 나가는 기일에서 더 넓다. 어느 쪽도 다른 쪽을 포함하지 않는다. -/
theorem joint_bill_and_japan (s : Suit) (four : Bool) (a : Standing) (h : a.examined = true → a.trained = true) :
    ((actsJointBill s four a = true ∧ actsJapan s a = false) ↔
      s ≠ .ruling ∧ four = true ∧ a.trained = true ∧ a.examined = false ∧
        a.joint = true ∧ a.together = true) ∧
    ((actsJapan s a = true ∧ actsJointBill s four a = false) ↔
      s ≠ .ruling ∧ a.examined = true ∧ a.joint = true ∧
        ((a.together = true ∧ four = false) ∨ (a.together = false ∧ a.leave = true))) := by
  obtain ⟨t, e, j, g, l⟩ := a
  cases s <;> cases four <;> cases t <;> cases e <;> cases j <;> cases g <;> cases l <;>
    simp_all [actsJapan, actsJointBill, attorneyActs]

/-- 다섯 곳의 법원. validity 특허의 유효성만 다투는 소송(아니면 침해소송), extra 그 나라가 따로 요구하는 자격이나 추천,
joint 변호사가 함께 맡음. 유럽은 통합특허법원협정 제48조를 쓴다. 미국의 특허대리인은 법원에서 대리하지 못한다. -/
def attorneyInCourt (validity extra joint : Bool) : Office → Bool
  | .kr => validity
  | .us => false
  | .ep => extra
  | .jp => validity || (extra && joint)
  | .cn => extra

theorem infringement_suits_abroad (e j : Bool) :
    attorneyInCourt false e j .kr = false ∧ attorneyInCourt false e j .us = false ∧
    ((attorneyInCourt false e j .ep = true ∧ attorneyInCourt false e j .jp = true ∧
      attorneyInCourt false e j .cn = true) ↔ e = true ∧ j = true) := by
  cases e <;> cases j <;> decide

end Pine.Compare
