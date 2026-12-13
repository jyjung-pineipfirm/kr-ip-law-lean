import Std
import DraftFacts

/-!
고정 판본의 문구, 숫자와 개정 전후의 차이를 검사한다. 원문 파싱과 법률 평가는
별도 단계다. 각 정리가 전제하는 자료와 독해의 한계는 TEXT.md를 참조한다.
-/
open DraftFacts
namespace Pine.Draft

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/- S01. 심사청구일 기준으로 표시한 개월 수와 그 뒤의 추가 개월을 구분한다. -/
def monthTotal (v : Nat × Nat) := v.1 + v.2

theorem timing_change :
    delayStart = 20110401 ∧ patChange = (18,24,6,9) ∧ utilChange = patChange ∧
    patLimits = (patChange.2.1,patChange.2.2.2,5) ∧ utilLimits = (24,9,3) ∧
    applicationBases = List.replicate 4 patLimits.1 := by decide

theorem form_lag :
    corrections = List.replicate 3 (patChange.1,15) ∧
    requests = [(patChange.1,12), (patLimits.1,6), (patLimits.1,6)] ∧
    corrections.map monthTotal = [33,33,33] ∧ requests.map monthTotal = [30,30,30] := by
  decide

theorem same_target (extra : Nat) :
    patLimits.1 + extra = monthTotal (corrections.getD 2 (0,0)) ↔ extra = 9 := by
  have b : patLimits.1 = 24 := by decide
  have v : monthTotal (corrections.getD 2 (0,0)) = 33 := by decide
  rw [b, v]
  omega

theorem same_offset (extra : Nat) :
    utilLimits.1 + extra = patChange.1 + extra + 6 := by
  have a : utilLimits.1 = 24 := by decide
  have b : patChange.1 = 18 := by decide
  omega

/-- Only the time bounds. Assumes a timely request, an earlier amendment and no exclusion. -/
def inside (limits : Nat × Nat × Nat) (filingToExam target : Nat) : Bool :=
  decide (limits.1 < target ∧ filingToExam + target ≤ 12 * limits.2.2)

theorem copy_crosses_cap :
    let pair := corrections.getD 2 (0,0)
    let intended := monthTotal pair
    let copied := utilLimits.1 + pair.2
    intended = 33 ∧ copied = 39 ∧ inside utilLimits 0 intended = true ∧
    inside utilLimits 0 copied = false ∧ inside patLimits 0 copied = true := by decide

theorem utility_limit (lag : Nat) :
    inside utilLimits lag 33 = true ↔ lag ≤ 3 := by
  have eq : utilLimits = (24,9,3) := by decide
  simp only [inside, eq, decide_eq_true_eq]
  omega

/- S02. A deliberately weak necessary condition for Korean transcription in these examples. -/
def hasKorean (s : String) : Bool :=
  s.toList.any fun c => decide (0xAC00 ≤ c.toNat ∧ c.toNat ≤ 0xD7A3)

def hasLatin (s : String) : Bool :=
  s.toList.any fun c => decide ((65 ≤ c.toNat ∧ c.toNat ≤ 90) ∨ (97 ≤ c.toNat ∧ c.toNat ≤ 122))

theorem script_witness :
    instruction = "외래어표기법에따라국어로음역하여적습니다" ∧
    languageFields.length = 3 ∧
    (languageFields.all fun s => "영문표기】".toList.reverse.isPrefixOf s.toList.reverse) = true ∧
    examples.length = languageFields.length ∧ examples.all hasLatin = true ∧
    examples.any hasKorean = false ∧ hasKorean "한글" = true := by decide +kernel

theorem design_regression :
    let old := "특허청장"
    let current := "지식재산처장"
    reinsertedByOrder = old ∧
    designOffices = [(old,old), (current,current), (current,reinsertedByOrder),
                     (current,reinsertedByOrder)] ∧ current ≠ old := by decide

theorem product_field :
    productLabels = [("상품명","상품명"),("상표명","상품명"),("상표명","상표명")] ∧
    productLabels.map (fun x => x.1 == x.2) = [true,false,true] := by decide

theorem adjacent_words :
    repetitions.length = 2 ∧ repetitions.all (fun x => x.1 == x.2 && x.1 == "있는") = true := by
  decide

/- S06. Track bracket type and nesting. For the 11 reviewed spans the ends are fixed
   by the next label or instruction. This is not a full grammar for the application. -/
def closing : Char → Option Char
  | '(' => some ')'
  | '[' => some ']'
  | '【' => some '】'
  | '「' => some '」'
  | _ => none

def scan : List Char → List Char → Bool
  | [], stack => stack.isEmpty
  | c::rest, stack =>
    match closing c with
    | some x => scan rest (x::stack)
    | none =>
      if [')',']','】','」'].contains c then
        match stack with
        | [] => false
        | x::xs => if c == x then scan rest xs else false
      else scan rest stack

def balanced (s : String) := scan s.toList []

theorem bracket_witnesses :
    delimiters.length = 11 ∧ delimiters.any balanced = false ∧
    correctFields.length = 2 ∧ correctFields.all balanced = true ∧
    balanced "【예]" = false ∧ balanced "([)]" = false ∧ balanced "([예])" = true := by
  decide +kernel

/- R01, R02. The first mismatch is a one-syllable change in a defined expression.
   A spelling correction does not itself change the rounding operation. -/
def differences : List Char → List Char → Nat
  | [], ys => ys.length
  | xs, [] => xs.length
  | x::xs, y::ys => (if x == y then 0 else 1) + differences xs ys

def oneChange (s t : String) := s.length == t.length && differences s.toList t.toList == 1

theorem committee_witness :
    committees = ["심의위원회","심의위원회","심의의원회","심의위원회","심의의원회"] ∧
    oneChange (committees.getD 0 "") (committees.getD 2 "") = true := by decide +kernel

theorem spelling_and_operation :
    oneChange (decimalWords.getD 0 "") (decimalWords.getD 1 "") = true ∧
    decimalWords = ["소숫점","소수점","소숫점"] ∧ roundingWords = ["버린다","올림한다"] ∧
    (70+70+50+2)/3 = (64 : Nat) ∧ (70+70+50)/3 = (63 : Nat) := by decide +kernel

theorem chart_edit_preserves_old_prefix :
    chartBefore = [5,1,1] ∧ chartAfter = chartBefore ∧ chartAfter.sum = 7 ∧
    chartEdit.1 ≠ chartEdit.2 ∧ "특허청(".toList.isPrefixOf chartEdit.1.toList = true ∧
    "특허청(".toList.isPrefixOf chartEdit.2.toList = true := by decide +kernel

theorem government_property :
    propertyOffices = ("기획재정부장관","재정경제부장관") ∧
    propertyOffices.1 ≠ propertyOffices.2 := by decide

def elapsed (dateCode : Nat) := throughDates.filter (· < dateCode)

theorem old_fee_proviso :
    examFees = [30000,50000,50000] ∧ examStop = 20151231 ∧
    elapsed examStop = [] ∧ elapsed (examStop+1) = [examStop] ∧
    elapsed asOf = [examStop] ∧ (elapsed 20261231).length = 1 ∧
    (elapsed 20270101).length = 6 ∧ throughDates.length = 8 := by decide


/- R06. A literal replacement must find the designated provision and the words.
   Use character lists to keep the search reducible by the kernel. -/
def editOnce (old newText : List Char) : List Char → Option (List Char)
  | [] => none
  | x::xs =>
    if old.isEmpty then none
    else if old.isPrefixOf (x::xs) then some (newText ++ (x::xs).drop old.length)
    else (editOnce old newText xs).map (x :: ·)

def applyText (s : String) : Option (List Char) :=
  editOnce substitution.1.toList substitution.2.toList s.toList

def onNote (whichNote : Nat) (notes : String × String) :=
  match whichNote with
  | 2 => applyText notes.1
  | 3 => applyText notes.2
  | _ => none

def extracted (ls : List (String × String)) (i : Nat) := ls.getD i ("","")

theorem literal_target_fails :
    let old := extracted tableOne 0
    targetNote = 3 ∧
    substitution = ("산업통상자원부장관","산업통상부장관") ∧
    old.2.toList.head? = some '3' ∧ onNote targetNote old = none ∧
    tableOne = List.replicate 3 old := by decide +kernel

theorem alternative_target_changes_text :
    let old := extracted tableOne 0
    old.1.toList.head? = some '2' ∧ (onNote 2 old).isSome = true ∧
    onNote 2 old ≠ some (extracted tableOne 2).1.toList := by decide +kernel

theorem adjacent_edits_match :
    let old := extracted tableTwo 0
    let after := extracted tableTwo 1
    old ≠ after ∧ after = extracted tableTwo 2 ∧
    applyText old.1 = some after.1.toList ∧
    applyText old.2 = some after.2.toList := by decide +kernel

theorem former_ministry :
    contentOffices = List.replicate 2 "과학기술정보통신부장관" ++
                     List.replicate 4 "미래창조과학부장관" := by decide

/- R08, C01. Do not infer a missing legal rule merely from absent labels. -/
def varietyGap (ns : List (Nat × Nat)) :=
  ns.contains (52,0) && !ns.contains (53,0) && ns.contains (54,0)

theorem gap_since_enactment :
    varietyNumbers.length = 3 ∧ varietyNumbers.all varietyGap = true := by decide +kernel

theorem phased_numbers :
    asOf < stagedStart ∧ stagedStart = 20270101 ∧
    nowCopyright = [0,2,3,4,5,8,9,10] ∧ nextCopyright = [0,2,3,4,5,6,7,8,9,10] ∧
    nextCopyright.filter (fun x => !nowCopyright.contains x) = [6,7] := by decide

/- R09. Scope of the court order only. Do not forecast the legal effect after the deadline. -/
inductive Party where | individual | corporation | limited
  deriving DecidableEq, Repr
inductive Review where | outsideOrder | beforeOrder | continued | recheck
  deriving DecidableEq, Repr

def reviewAt (subject : Party) (dateCode : Nat) (amended : Bool) : Review :=
  if subject != .individual then .outsideOrder
  else if dateCode < decision then .beforeOrder
  else if amended || dateCode > lastDay then .recheck
  else .continued

theorem continued_scope :
    decidedClass = "제5조제1항에따라등록한변리사" ∧ decision = 20260429 ∧ lastDay = 20271031 ∧
    reviewAt .individual asOf false = .continued ∧
    reviewAt .corporation asOf false = .outsideOrder ∧
    reviewAt .limited asOf false = .outsideOrder ∧
    reviewAt .individual asOf true = .recheck ∧
    reviewAt .individual 20271101 false = .recheck := by decide

theorem continued_exactly (d : Nat) (a : Bool) :
    reviewAt .individual d a = .continued ↔ decision ≤ d ∧ d ≤ lastDay ∧ a = false := by
  cases a <;> simp [reviewAt] <;> split <;> simp_all <;> omega

/- W01. Only ordinary annual payment with a filed form. -/
theorem wrong_box :
    feeBoxes = ["설정등록료","연차등록료","설정등록료"] ∧
    feeBoxes[0]? = feeBoxes[2]? ∧ feeBoxes[1]? ≠ feeBoxes[2]? := by decide


/- W02, W03, W10. Calendar witnesses for an ordinary non-midnight event, without
   holiday carry or extensions. Restrict events to days 1–27. Month-end and
   corresponding-day exceptions are intentionally outside this comparison. -/
structure Day where
  y : Nat
  m : Nat
  d : Nat
  deriving DecidableEq, Repr

def Day.code (v : Day) := 10000*v.y + 100*v.m + v.d
def Day.inSample (v : Day) := decide (1 ≤ v.m ∧ v.m ≤ 12 ∧ 1 ≤ v.d ∧ v.d ≤ 27)

def leap (y : Nat) : Bool :=
  y % 400 == 0 || (y % 4 == 0 && y % 100 != 0)

def monthDays (y m : Nat) : Nat :=
  if m == 2 then (if leap y then 29 else 28)
  else if [4,6,9,11].contains m then 30 else 31

def Day.monthsFrom (t : Day) (n : Nat) : Day :=
  let i := t.m - 1 + n
  ⟨t.y + i/12, i%12+1, t.d⟩

def Day.next (t : Day) : Day :=
  if t.d < monthDays t.y t.m then {t with d := t.d+1}
  else {(t.monthsFrom 1) with d := 1}

def Day.daysFrom (t : Day) : Nat → Day
  | 0 => t
  | n+1 => (t.daysFrom n).next

inductive UnitOfTime where | days | months
  deriving DecidableEq, Repr
abbrev Span := UnitOfTime × Nat

def deadline (t : Day) (s : Span) : Option Nat :=
  if !t.inSample then none else
    match s.1 with
    | .days => some (t.daysFrom s.2).code
    | .months => some (t.monthsFrom s.2).code

def firstStatement : Span := (.months, opposition.getD 2 0)
def appealGuide : Span := (.days, refusal.getD 1 0)

def oppositionPeriod (publication : Nat) : Span :=
  if publication < oppositionStart then (.months,2) else (.days,opposition.getD 0 0)

def appealPeriod (service : Nat) : Span :=
  if service < refusalStart then (.days,30) else (.months,refusal.getD 0 0)

theorem publication_boundary :
    opposition = [30,30,2,30,30,2] ∧ oppositionStart = 20250722 ∧
    oppositionPeriod 20250721 = (.months,2) ∧ oppositionPeriod 20250722 = (.days,30) ∧
    opposition[0]? = opposition[3]? ∧ opposition[1]? = opposition[4]? := by decide

theorem service_boundary :
    refusal = [3,30] ∧ refusalStart = 20220420 ∧
    appealPeriod 20220419 = (.days,30) ∧ appealPeriod 20220420 = (.months,3) := by decide

def april : Day := ⟨2026,4,8⟩

theorem forty_days :
    (april.daysFrom 40).code = 20260518 ∧
    deadline april (oppositionPeriod april.code) = some 20260508 ∧
    deadline april firstStatement = some 20260608 ∧
    deadline april (appealPeriod april.code) = some 20260708 ∧
    deadline april appealGuide = some 20260508 ∧
    20260508 < 20260518 ∧ 20260518 < 20260608 ∧ 20260518 < 20260708 := by decide +kernel

theorem month_end_guard :
    deadline ⟨2024,1,31⟩ (.months,1) = none ∧
    deadline ⟨2024,2,1⟩ (.days,30) = some 20240302 ∧
    deadline ⟨2025,2,1⟩ (.days,30) = some 20250303 := by decide

theorem decision_vs_receipt :
    trademarkPayment = [2,2] ∧
    deadline ⟨2026,4,2⟩ (.months,trademarkPayment.getD 1 0) = some 20260602 ∧
    deadline april (.months,trademarkPayment.getD 0 0) = some 20260608 ∧
    20260602 < 20260604 ∧ 20260604 ≤ 20260608 := by decide

/- W04–W08, W11. Only time, type and label differences are tested here. -/
def examPeriodYears (filed : Nat) :=
  if filed < examStart then 5 else examYears.getD 0 0

theorem exam_transition :
    examStart = 20170301 ∧ examPeriodYears 20170228 = 5 ∧
    examPeriodYears 20170301 = 3 ∧
    examPeriodYears 20220101 < 4 ∧ 4 < examYears.getD 1 0 := by decide

def relatedPeriodYears (filed : Nat) (expiredAtChange : Bool) :=
  if filed < designStart || expiredAtChange then 1 else relatedYears.getD 0 0

theorem related_transition :
    designStart = 20231221 ∧ relatedYears = [3,1] ∧
    relatedPeriodYears 20231220 false = 1 ∧ relatedPeriodYears 20231221 true = 1 ∧
    relatedPeriodYears 20231221 false = 3 ∧
    12 * relatedYears.getD 1 0 < 18 ∧ 18 < 12 * relatedPeriodYears 20250708 false := by decide

theorem annual_start_year :
    annualStart = [3,4,2] ∧ annualStart.getD 0 0 + 1 = annualStart.getD 1 0 ∧
    annualStart.getD 2 0 ≤ annualStart.getD 0 0 := by decide

theorem revival_dates :
    designRevival = [2,1,14,6] ∧
    deadline april (.days,designRevival.getD 2 0) = some 20260422 ∧
    deadline april (.months,designRevival.getD 0 0) = some 20260608 ∧
    designRevival.getD 3 0 < 8 ∧ 8 < 12 * designRevival.getD 1 0 := by decide

theorem no_service_class :
    changeClasses.length = 3 ∧ changeClasses.contains "상표등록출원" = true ∧
    changeClasses.contains "서비스표등록출원" = false := by decide +kernel

theorem deleted_procedure :
    noveltyPara2 = "삭제" ∧ formerProofDays = 30 ∧ designStart = 20231221 := by decide


/- C02. Expand schedule intervals to (year, base, per claim).
   These are listed fees, not the possible term of any given right. -/
abbrev Band := Nat × Nat × Nat × Nat
abbrev Rate := Nat × Nat × Nat

def annual (bands : List Band) : List Rate :=
  bands.flatMap fun (lo, hi, base, perClaim) =>
    (List.range (hi+1-lo)).map (fun i => (lo+i,base,perClaim))

def covers (bs : List Band) (last : Nat) :=
  (annual bs).map Prod.fst == (List.range last).map (· + 1)

theorem annual_controls :
    covers koP 25 = true ∧ covers koU 15 = true ∧ covers koD 20 = true ∧ covers koDP 20 = true ∧
    annual koP = annual enP ∧ annual koU = annual enU ∧
    annual koD = annual enD ∧ annual koDP = annual enDP ∧
    (annual koP ++ annual koU ++ annual koD ++ annual koDP).length = 80 := by decide +kernel

def charge (n : Nat) (v : Rate) : Nat := v.2.1 + n * v.2.2

theorem all_claim_counts (n : Nat) :
    (annual koP).map (charge n) = (annual enP).map (charge n) ∧
    (annual koU).map (charge n) = (annual enU).map (charge n) := by
  obtain ⟨_,_,_,_,p,u,_⟩ := annual_controls
  rw [p,u]
  exact ⟨rfl,rfl⟩

/- W09. Compare 100 × amounts first. Rounding is not needed in the exact example. -/
theorem late_table :
    lateBands = [(1,3),(2,6),(3,9),(4,12),(5,15),(6,18)] ∧ multipliers = [2,2,2] ∧
    lateBands.all (fun x => x.2 ≤ 18) = true := by decide

theorem late_strictly_below_double (fee n rate : Nat) (positive : 0 < fee)
    (listed : (n,rate) ∈ lateBands) :
    fee * (100+rate) < fee * (100 * multipliers.getD 2 0) := by
  have bound := List.all_eq_true.mp late_table.2.2 _ listed
  have cap : rate ≤ 18 := of_decide_eq_true bound
  have mult : multipliers.getD 2 0 = 2 := by decide
  rw [mult]
  exact Nat.mul_lt_mul_of_pos_left (by omega) positive

def exampleFee : Nat := charge 1 ((annual koP).getD 3 (0,0,0))

theorem late_example :
    exampleFee = 56000 ∧
    exampleFee * (100 + (lateBands.getD 0 (0,0)).2) = 100 * 57680 ∧
    exampleFee * (100 + (lateBands.getD 5 (0,0)).2) = 100 * 66080 ∧
    exampleFee * multipliers.getD 0 0 = 112000 := by decide

/- Adjacency test for published lists. Use 1, 1-2, 1-3, 2 for Korean branch labels. -/
def follows (a b : Nat × Nat) : Bool :=
  b == (a.1+1,0) || (a.1 != 0 && b == (a.1, if a.2 == 0 then 2 else a.2+1))

theorem numbering_controls :
    follows (1,0) (1,2) = true ∧ follows (1,2) (1,3) = true ∧
    follows (1,3) (2,0) = true ∧ follows (1,0) (1,1) = false ∧
    follows (1,0) (1,0) = false ∧ follows (52,0) (54,0) = false ∧
    follows (51,5) (51,8) = false := by decide

/- S07. The second block in the 2026 file is the unchanged 2025 block.
   Digests represent whitespace-normalized text. Their calculation is checked in Python. -/
theorem delivery_history :
    deliveryModes = [["송달함"],["송달함","송달함"],["청사","송달함"]] ∧
    blockLengths = [[4491],[4497,4497],[4409,4497]] ∧
    deliveryDigests.length = 4 ∧ deliveryDigests[0]? = deliveryDigests[1]? ∧
    deliveryDigests[1]? = deliveryDigests[3]? ∧ deliveryDigests[2]? ≠ deliveryDigests[3]? := by
  decide +kernel

/- S08. Compare only the declaration sheets on pages 6–10. The checklist and
   the explanation for the missing sheet are present elsewhere in the form. -/
abbrev Declaration := Nat × Nat
def actual : List Declaration := englishEditions.getD 6 []
def expected : List Declaration := checklist.map fun i => (i, 210+i)

theorem pct_controls :
    checklist = [1,2,3,4,5] ∧ international = expected ∧
    parallelForms = [expected,expected] ∧ englishEditions[0]? = some expected ∧
    portalExample = expected ∧ portalExample[2]? ≠ actual[2]? := by decide

theorem pct_missing_sheet :
    actual = [(1,211),(2,212),(2,212),(4,214),(5,215)] ∧
    (actual.map Prod.fst).count 2 = 2 ∧ (actual.map Prod.fst).count 3 = 0 ∧
    actual[1]? = actual[2]? ∧ actual[2]? ≠ international[2]? := by decide +kernel

theorem pct_history :
    englishEditions = expected :: List.replicate 6 actual ∧
    sameSevenEight = [false,true,true,true,true,true,true] := by decide +kernel

theorem pct_restore (v : Declaration) :
    actual.set 2 v = expected ↔ v = (3,213) := by
  have left : actual = [(1,211),(2,212),(2,212),(4,214),(5,215)] :=
    pct_missing_sheet.1
  have right : expected = [(1,211),(2,212),(3,213),(4,214),(5,215)] := by decide
  rw [left, right]
  simp

theorem pct_not_just_a_label :
    actual.set 2 (3,212) ≠ expected ∧ actual.set 2 (2,213) ≠ expected ∧
    actual.set 2 (3,213) = international := by decide

end Pine.Draft
