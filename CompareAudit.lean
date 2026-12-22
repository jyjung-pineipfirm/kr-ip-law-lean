import Compare

/-!
Lean recalculates every column of every row. Inputs and reference outputs come from
compare_grid.py. No document parsing, networking or legal classification occurs here.
-/
open Pine.Compare
namespace Pine.CompareGrid

def check (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

def flag (n : Nat) := n == 1
def bit (b : Bool) : Nat := if b then 1 else 0

/-- Fixed column order: Korea, United States, Europe, Japan, China. -/
def offices : List (String × Office) :=
  [("kr", .kr), ("us", .us), ("ep", .ep), ("jp", .jp), ("cn", .cn)]

/-- One value with the name of its column. A swapped or renamed column stops the run. -/
abbrev Cell := String × Bool
def five (f : Office → Bool) : Option (List Cell) := some (offices.map fun o => (o.1, f o.2))
/-- The same five columns where the Korean one shows a reading of the text, not settled law. -/
def fiveText (f : Office → Bool) : Option (List Cell) :=
  some (("kr_text", f .kr) :: offices.tail.map fun o => (o.1, f o.2))

def flaw : Nat → Option Flaw
  | 0 => some .document
  | 1 => some .examined
  | 2 => some .publicUse
  | 3 => some .enablement
  | 4 => some .newMatter
  | _ => none

def step (n : Nat) : Option Step := allSteps[n]?

def revival : Nat → Option Revival
  | 0 => some .fee
  | 1 => some .retrial
  | 2 => some .examination
  | 3 => some .reexamination
  | _ => none

def ending : Nat → Option Ending
  | 0 => some .refusedNoTitle
  | 1 => some .refusedOther
  | 2 => some .withdrawn
  | 3 => some .pending
  | 4 => some .voidedNoTitle
  | 5 => some .voidedOther
  | _ => none

def draft (n : Nat) : Option Draft := [Draft.before, .first, .second][n]?
def stage (n : Nat) : Option Stage := [Stage.absent, .board, .suit, .closed, .final][n]?
def attack (n : Nat) : Option Attack := [Attack.cancellation, .invalidation][n]?
def suit (n : Nat) : Option Suit := [Suit.ruling, .infringement, .infringementAppeal][n]?

/-- See COMPARE.md and COMPARE-METHOD.md for input order, column meaning and limits. -/
def evaluate : String → List Nat → Option (List Cell)
  | "K01a", [j, w, late, c] => five fun o => priorityKept j w (priorityStandard o) late c
  | "K01b", [j, w, late, c] =>
      some [("patent", priorityKept j w (priorityStandard .kr) late c),
        ("design", priorityKept j w .justCause late c),
        ("bill2222678", priorityKept j w .notDeliberate late c)]
  | "K01c", [granted] => five fun o => receivingEffect (notified49ter o) (flag granted)
  | "K02", [file, e, w, t, b] => five fun o => disclosureSaved o file e w t (flag b)
  | "K03a", [n, c, s, k, u] =>
      five fun o => supplyLiable o ⟨flag n, flag c, flag s, flag k, flag u⟩
  | "K03b", [n, c, s, k, u] =>
      let p : Part := ⟨flag n, flag c, flag s, flag k, flag u⟩
      some [("now", supplyLiable .kr p), ("repaired", supplyRepaired p)]
  | "K04a", [b, r, x] => five fun o => licenceHolds o (flag b) (flag r) (flag x)
  | "K04b", [b, r, k] =>
      some [("kr", licenceHolds .kr (flag b) (flag r) false),
        ("de", licenceHolds .ep (flag b) (flag r) false),
        ("uk_es", noticeLicenceHolds (flag b) (flag r) (flag k))]
  | "K05a", p :: e :: l => five fun o => mayCorrect o (flag p) (flag e) (l.map flag)
  | "K05b", e :: had :: l =>
      some [("now", mayCorrect .kr false (flag e) (l.map flag)),
        ("bill2223731", billCorrect (flag had) (flag e) (l.map flag)),
        ("abandon", mayAbandon (flag e) (l.map flag))]
  | "K05c", [a, b, fa, fb] =>
      some [("all_waived", waivedForAll (flag a) (flag b) (flag fa) (flag fb)),
        ("filer_waived", waivedForFiler (flag a) (flag b) (flag fa) (flag fb))]
  | "K06a", [n, e, d, b, a] => five fun o => extensionOpen o (flag n) e d b a
  | "K06b", [n, e, d, b, a] =>
      some [("now", extensionOpen .kr (flag n) e d b a),
        ("repaired", extensionRepaired (flag n) e d b a), ("stranded", strandedApproval e d b a)]
  | "K07", [i, t, f] => do
      let g ← flaw f
      five fun o => mayChallenge o (flag i) (flag t) g
  | "K08a", [y, p, f, s] => fiveText fun o => patentPrevails o y p f s
  | "K08b", [p, f, s] =>
      some [("treaty_text", patentPrevails .kr 0 p f s),
        ("domestic", !startedBefore (priorUseCutoff true p f) s),
        ("treaty_priority", koreaByPriority p f s)]
  | "K09", [m, c] => five fun o => entryKept o (flag m) c
  | "K10", [s, p, c] => five fun o => mayRetry o (flag s) (flag p) (flag c)
  | "K11", [o, a] =>
      some [("kr_patent", supplyCovered .patentKr (flag o) (flag a)),
        ("jp_patent", supplyCovered .patentJp (flag o) (flag a)),
        ("kr_design", supplyCovered .designKr (flag o) (flag a)),
        ("kr_trademark", supplyCovered .trademarkKr (flag o) (flag a))]
  | "K12a", [p, f] => five fun o => graceKept o p f
  | "K12b", [p, f] => some [("treaty", graceKr false p f), ("domestic", graceKr true p f)]
  | "K13a", [b, n, j, c] => do
      let s ← step n
      let other ← japanStandard s
      some [("kr", (koreaStandard (flag b) s).admits j c), ("jp", other.admits j c)]
  | "K13b", [j, c] =>
      some [("appeal", (koreaStandard false .appeal).admits j c),
        ("reexamination", (koreaStandard false .reexamination).admits j c)]
  | "K13c", [j, c] =>
      some [("patent", (koreaStandard false .priorityPaper).admits j c),
        ("design", Standard.justCause.admits j c)]
  | "K13d", [n, j, c] => do
      let s ← step n
      some [("now", (koreaStandard false s).admits j c),
        ("from2027", (koreaStandard true s).admits j c)]
  | "K14", [r, lost, back, s] => do
      let x ← revival r
      some [("now", userSafe (protectsKr x) lost back s), ("uniform", userSafe true lost back s)]
  | "K15a", [a, r, d] =>
      some [("literal", succeedsLiteral (flag a) (flag r) (flag d)),
        ("purposive", succeedsPurposive (flag a) (flag r) (flag d))]
  | "K15b", [r, len, now] =>
      some [("reported", declineOpen (some r) len now), ("unreported", declineOpen none len now)]
  | "K15c", [a, r, d, x] =>
      some [("kr", beatsRival (succeedsPurposive (flag a) (flag r) (flag d)) (flag x)),
        ("jp", belongsJapan (flag a))]
  | "K16", [d, r, t] =>
      some [("patent_act", ownerByPatentAct (if r = 0 then none else some r) t),
        ("promotion_act", ownerByPromotionAct d t)]
  | "K17", [e, j, t] => do
      let x ← ending e
      some [("kr", backdatedKr x (flag t)), ("ep", backdatedEp x (flag j) (flag t))]
  | "K18", [p, o, s, a] =>
      some [("effective", editTakesEffect (flag p) (flag o)),
        ("printed", editPrinted (flag p) (flag o) (flag s) (flag a)),
        ("grant_stands", !grantReopened (flag o))]
  | "K19", [i, k, f, o] =>
      some [("suit", infringementSuit (flag i) (flag k) (flag f) (flag o)),
        ("trial", scopeTrial (flag i) (flag k) (flag f) (flag o))]
  | "K20", [n, m, x, h] =>
      some [("home_before", partHome false (flag n) (flag m) (flag x) (flag h)),
        ("home_after", partHome true (flag n) (flag m) (flag x) (flag h)),
        ("anywhere_before", partAnywhere false (flag n) (flag m) (flag x) (flag h)),
        ("anywhere_after", partAnywhere true (flag n) (flag m) (flag x) (flag h))]
  | "K21", [r, o, w, q] => do
      let d ← draft q
      some [("patent", basisPatent .second (flag r) (flag o) (flag w) == d),
        ("before_decision", basisBeforeDecision .second (flag r) (flag o) (flag w) == d),
        ("on_appeal", basisOnAppeal .second (flag r) (flag o) (flag w) == d)]
  | "K22a", [v, s] => do
      let x ← stage s
      five (separateRoute (flag v) x)
  | "K22b", [c, i] => do
      let x ← stage c
      let y ← stage i
      some [("kr", correctionKr x y), ("jp", correctionJp x y)]
  | "K22c", [p, a, d, t] =>
      let allowed := correctionKr (if flag p then .board else .absent) (stageOn a t)
      some [("open", allowed), ("reflected", allowed && suitReflects a d t)]
  | "K22d", [a, m] => do
      let x ← attack a
      let chance := if flag m then courtChance else noticedChance
      some [("now", chance .koreaNow x), ("jp", chance .japan x), ("bill2223731", chance .bill x)]
  | "K23a", [v, e, j] => five (attorneyInCourt (flag v) (flag e) (flag j))
  | "K23b", [s, f, t, e, j, g, l] => do
      let x ← suit s
      let a : Standing := ⟨flag t, flag e, flag j, flag g, flag l⟩
      some [("now", attorneyActs x), ("jp", actsJapan x a),
        ("bill2202604", actsJointBill x (flag f) a), ("bill2210297", actsLeaveBill x (flag f) a)]
  | _, _ => none

/-- Not all columns agree. -/
def split : List Bool → Bool
  | [] => false
  | a :: rest => rest.any (· != a)

/-- Korea refuses what the other four accept. Counted only where the columns are the five offices. -/
def koreaAlone : List Cell → Bool
  | ("kr", a) :: rest => rest.length == 4 && !a && rest.all (·.2)
  | _ => false

structure Tally where
  names : String
  total : Nat := 0
  apart : Nat := 0
  korea : Nat := 0

def rows (path header : String) : IO (Array String) := do
  let raw ← IO.FS.lines path
  check (raw[0]? == some header) s!"wrong header: {path}"
  return raw.extract 1 raw.size

def run : IO Unit := do
  let states ← rows "compare_cases.tsv" "rule\tinput\tresult"
  let mut obs : Std.HashMap String Tally := {}
  let mut seen : Std.HashSet String := {}
  let mut apart := 0
  let mut korea := 0
  for line in states do
    let [rule, codes, result] := line.splitOn "\t"
      | throw (IO.userError s!"columns: {line}")
    let key := rule ++ ":" ++ codes
    check (!seen.contains key) s!"duplicate input: {key}"
    seen := seen.insert key
    let some args := (codes.splitOn ",").mapM String.toNat?
      | throw (IO.userError s!"natural numbers required: {key}")
    check (String.intercalate "," (args.map toString) == codes) s!"noncanonical: {key}"
    let some cells := evaluate rule args | throw (IO.userError s!"unknown case: {key}")
    let values := cells.map (·.2)
    let text := String.join (values.map (toString ∘ bit))
    check (text == result) s!"result mismatch: {key} -> {text}"
    let old := obs.getD rule { names := String.intercalate "," (cells.map (·.1)) }
    obs := obs.insert rule { old with
      total := old.total + 1
      apart := old.apart + bit (split values)
      korea := old.korea + bit (koreaAlone cells) }
    apart := apart + bit (split values)
    korea := korea + bit (koreaAlone cells)
  let summary ← rows "compare_summary.tsv" "rule\tcolumns\tstates\tsplit\tkorea_alone"
  for line in summary do
    let [rule, columns, n, k, m] := line.splitOn "\t"
      | throw (IO.userError s!"summary: {line}")
    let some t := obs.get? rule | throw (IO.userError s!"rule: {rule}")
    check (t.names == columns) s!"column names: {rule}"
    check (0 < t.apart && t.apart < t.total) s!"missing witness/control: {rule}"
    let shown := if columns == "kr,us,ep,jp,cn" then toString t.korea else "-"
    check (toString t.total == n && toString t.apart == k && shown == m) s!"totals: {rule}"
    obs := obs.erase rule
  check (obs.isEmpty && summary.size == 41 && states.size == 2332) "coverage mismatch"
  IO.println s!"PASS {summary.size} comparisons, {states.size} rows, {apart} split, {korea} where Korea alone refuses"

end Pine.CompareGrid

def main : IO Unit := Pine.CompareGrid.run
