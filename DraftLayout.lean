import Std
import DraftLayoutFacts

/- Recheck textual form designators and page geometry. Positions use 1/100 pt.
   PDF parsing, placement of the original glyphs, and legal effect are external. -/
namespace Pine.Layout
open DraftLayoutFacts
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def discrepant := markers.filter fun (_,body,title) => body != title

def trimExtra (s : String) : String :=
  match s.toList.reverse with
  | '식' :: '서' :: '호' :: xs => String.mk (('식' :: '서' :: xs).reverse)
  | _ => s

theorem extra_designators :
    markers.length = 136 ∧
    discrepant = [("Dr:66:2:1", "별지제13호의5호서식", "별지제13호의5서식"),
                  ("Wr:98:5:0", "별지제54호의3호서식", "별지제54호의3서식")] ∧
    discrepant.all (fun (_,body,title) => trimExtra body == title) = true := by
  decide

theorem printed_designator :
    printedTitles.length = 521 ∧
    (printedTitles.filter (fun (_,label,page) => label != page)) =
      [(164173379,"별지제26호의3서식","별지제26호의3호서식")] ∧
    trimExtra "별지제26호의3호서식" = "별지제26호의3서식" ∧
    markers.contains ("Pr:50:4:2","별지제26호의3서식","별지제26호의3서식") = true := by
  decide

def selectLetters (p : Nat → Nat → Bool) : String :=
  String.mk ((letters.toList.zip extents).filterMap fun (c,l,r) =>
    if p l r then some c else none)

theorem clipped_tail :
    letters.toList.length = extents.length ∧
    letters = "additiontotheagent(s)" ∧
    selectLetters (fun l _ => edge ≤ l) = "otheagent(s)" ∧
    selectLetters (fun l r => l < edge && edge < r) = "t" := by
  decide

def lastX : Nat := extents.foldl (fun x v => max x v.2) 0

theorem fixed_line_fits (d : Nat) : lastX ≤ edge + d ↔ 4975 ≤ d := by
  have e : edge = 51440 := by decide
  have x : lastX = 56415 := by decide
  rw [e, x]
  omega

def intersects (r : BoxLine) : Bool :=
  r.x0 < r.x && r.x < r.x1 && max r.y0 r.top < min r.y1 r.bottom

def hits := certificates.map (fun rs => rs.filter intersects)

theorem seal_counts :
    certificates.map List.length = [16,16,24,16] ∧
    hits.map List.length = [7,4,24,16] ∧
    hits.flatten.length = 51 ∧
    (certificates.flatten.filter (fun r => !(intersects r))).length = 21 := by
  decide

theorem seal_examples :
    (hits.flatten.map BoxLine.file).contains 164173367 = true ∧
    (hits.flatten.map BoxLine.file).contains 164984857 = true ∧
    (certificates.flatten.map BoxLine.file).contains 164173379 = true ∧
    (hits.flatten.map BoxLine.file).contains 164173379 = false := by
  decide

-- An extra blank margin matters. With a positive width, touching a centerline
-- that only reaches the right edge of the word does not clear the stroke.
def clears (right center width margin : Nat) : Prop :=
  2 * right + width ≤ 2 * (center + margin)

theorem seal_clearance (d : Nat) :
    (∃ r, certificates.flatten.head? = some r ∧
      r.file = 164173367 ∧ (clears r.x1 r.x r.width d ↔ 1298 ≤ d)) := by
  let r : BoxLine := ⟨164173367,37968,65861,43257,66965,42061,63231,68121,204⟩
  refine ⟨r, rfl, rfl, ?_⟩
  change 2 * 43257 + 204 ≤ 2 * (42061 + d) ↔ 1298 ≤ d
  omega

end Pine.Layout
