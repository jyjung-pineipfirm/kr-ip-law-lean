import Logic

/-!
Lean recalculates both members of every comparison. Inputs and reference outputs come
from logic_grid.py. No document parsing, networking or legal classification occurs here.
-/
open Pine.Logic
namespace Pine.Grid

def check (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

def flag (n : Nat) := n == 1
def bit (b : Bool) : Nat := if b then 1 else 0
def pair (a b : Bool) := some (bit a, bit b)

def stage : Nat → Option Stage
  | 0 => some .pending
  | 1 => some .rejectedOpen
  | 2 => some .finalRefusal
  | 3 => some .abandoned
  | 4 => some .voided
  | 5 => some .withdrawn
  | _ => none

/-- See LOGIC.md and LOGIC-METHOD.md for input order, comparison direction and limits. -/
def evaluate : String → List Nat → Option (Nat × Nat)
  | "L01", [g, s, paid, x] => pair (restricted g paid x) (restricted s paid x)
  | "L02", [ok, f, a, e] => pair (priorGate (flag ok) f e) (priorGate (flag ok) a e)
  | "L03a", [f, a, w, t] => pair (addGate f a t) (undoGate w t)
  | "L03b", [cut, added, t] => pair (onceOnly cut added t) (recheck cut added t)
  | "L04", [inherited, last, s, t] =>
      pair (undoGate last t) (resolvedUndo (flag inherited) last s t)
  | "L05", [x, y] => do
      let a ← stage x
      let b ← stage y
      pair (many a b) (decide (a = .pending ∧ b = .pending))
  | "L06", [b, e, f, c] => some (grantBound b e f c, min (b + min f e) c)
  | "L07a", [g, a, b, both, exc] => some (netDelay g a b both exc, g - (a + b))
  | "L07b", [f, r, d] => some (grossDelay f r d, d - min f r)
  | "L08", [t, w, p] =>
      pair (timely w p && mustReturn t p) (timely w p && mustReturn w p)
  | "L09", [file, form, expiry, p] =>
      pair (feeCheck expiry form p) (feeCheck expiry file p)
  | "L10a", [a, b, c, d] => some (stepDomestic a b c d, domesticDay a c d)
  | "L10b", [_, b, c, d] => some (stepTreaty b c d, treatyDay c d)
  | "L10c", [a, b, c, d] => some (stepDomestic a b c d, stepTreaty b c d)
  | "L11a", [lang, tr, fee, last, now] =>
      pair (applicantGate (flag lang) (flag tr) (flag fee)) (thirdGate last now)
  | "L11b", [t, s, r] =>
      pair (replaceGate (flag t) (flag s) (flag r)) (flag t && flag s)
  | "L12", [a, b, e] =>
      pair (cancelGate true (flag a) (flag b) (flag e))
        (cancelGate false (flag a) (flag b) (flag e))
  | "L13", [newLaw, first, last, now] =>
      pair (noticeGate (flag newLaw) first now) (noticeGate (flag newLaw) last now)
  | "L14", [d, s, live, m] =>
      pair (relatedGate (flag d) (flag live) m) (chainGate (flag d) (flag s) (flag live) m)
  | "L15a", [d] => some (endYear d, d + 70)
  | "L15b", [id, d, finish] =>
      if (id = 43925 ∧ finish = 2034 ∨ id = 47596 ∧ finish = 2033) ∧ d = 1963 then
        some (inclusiveYears (d + 1) finish, yearsFor d)
      else none
  | "L16d", [q, d, s, r] | "L16e", [q, d, s, r] =>
      pair (withDeeming (flag q) d s r) (calendarOnly (flag q) d r)
  | "L17a", [r] => pair (deferrable r 24 60) (deferrable r 24 36)
  | "L17b", [r] => pair (deferrable r 24 36) (inclusiveDeferral r 24 36)
  | "L17c", [g, t] =>
      pair (deferrable (t-g) 24 60) (inclusiveDeferral (t-g) 24 36)
  | "L18a", [h,i,n,e] =>
      pair (viaClaim (flag h) (flag i) (flag n) (flag e))
        (inParagraph (flag h) (flag i) (flag n) (flag e))
  | "L18b", [h,i,n,e] =>
      pair (viaClaim (flag h) (flag i) (flag n) (flag e)) (flag h && flag e)
  | "L19a", [p,l,pc,lc] =>
      pair (allConsents (flag p) (flag l) (flag pc) (flag lc))
        (anyConsent (flag p) (flag l) (flag pc) (flag lc))
  | "L19b", [p,l,pc,lc,pd,ld] =>
      pair (allConsents (flag p) (flag l) (flag pc) (flag lc))
        (documents (flag p) (flag l) (flag pd) (flag ld))
  | "L20", [action,alive,s,t] =>
      if action ≤ 1 then pair (groupCheck (flag s) (flag t)) (baseOnly (flag alive) (flag s) (flag t))
      else none
  | "L21", [claim, action] => do
      let state : Disposition ← match action with
        | 0 => some .neither
        | 1 => some .confiscation
        | 2 => some .delivery
        | _ => none
      pair (permitted true (flag claim) state) (permitted false (flag claim) state)
  | "L22a", [a, c] => pair (onlyIf (flag a) (flag c)) (unlessBlocked (flag a) (flag c))
  | "L22b", [a, c, e] =>
      pair (onlyIf (flag a) (flag c)) (unlessBlocked (flag a) (flag c || flag e))
  | _, _ => none

abbrev Counts := Std.HashMap String (Nat × Nat)

def rows (path header : String) : IO (Array String) := do
  let raw ← IO.FS.lines path
  check (raw[0]? == some header) s!"wrong header: {path}"
  return raw.extract 1 raw.size

def run : IO Unit := do
  let states ← rows "logic_cases.tsv" "rule\tinput\ta\tb"
  let mut obs : Counts := {}
  let mut seen : Std.HashSet String := {}
  let mut diff := 0
  for line in states do
    let [rule, codes, left, right] := line.splitOn "\t"
      | throw (IO.userError s!"columns: {line}")
    let key := rule ++ ":" ++ codes
    check (!seen.contains key) s!"duplicate input: {key}"
    seen := seen.insert key
    let some args := (codes.splitOn ",").mapM String.toNat?
      | throw (IO.userError s!"natural numbers required: {key}")
    check (String.intercalate "," (args.map toString) == codes) s!"noncanonical: {key}"
    let some (a,b) := evaluate rule args | throw (IO.userError s!"unknown case: {key}")
    check (toString a == left && toString b == right) s!"result mismatch: {key} -> {a},{b}"
    let (n,k) := obs.getD rule (0,0)
    let delta := bit (a != b)
    obs := obs.insert rule (n+1,k+delta)
    diff := diff + delta
  let summary ← rows "logic_summary.tsv" "rule\tstates\tdifferent"
  for line in summary do
    let [rule, n, k] := line.splitOn "\t" | throw (IO.userError s!"summary: {line}")
    let some (total, changed) := obs.get? rule | throw (IO.userError s!"rule: {rule}")
    if rule == "L18a" || rule == "L22a" then
      check (changed == 0) "equivalence failed"
    else
      check (0 < changed && changed < total) s!"missing witness/control: {rule}"
    check (toString total == n && toString changed == k) s!"totals: {rule}"
    obs := obs.erase rule
  check (obs.isEmpty && summary.size == 34 && states.size == 4188) "coverage mismatch"
  IO.println s!"PASS {summary.size} comparisons, {states.size} rows, {diff} differing, {states.size - diff} equal"

end Pine.Grid

def main : IO Unit := Pine.Grid.run
