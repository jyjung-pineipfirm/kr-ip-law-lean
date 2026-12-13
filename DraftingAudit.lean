import Drafting

/-! Runtime replay of all numbering groups, fee rows and restricted calendar samples.
Runtime checks are accounted for separately from the theorems in Drafting.lean. -/
open DraftFacts Pine.Draft
namespace Pine.DraftRun

def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

def rows (file header : String) : IO (Array String) := do
  let lines ← IO.FS.lines file
  check (lines.size > 1 && lines[0]? == some header) s!"header {file}"
  return lines.extract 1 lines.size

def parseLabel (s : String) : Option (Nat × Nat) := do
  match s.splitOn "-" with
  | [a] => return (← a.toNat?, 0)
  | [a,b] => return (← a.toNat?, ← b.toNat?)
  | _ => none

def display (v : Nat × Nat) : String :=
  if v.2 == 0 then toString v.1 else s!"{v.1}-{v.2}"

def checkLabels : IO Unit := do
  let data ← rows "draft_sequences.tsv" "level\tparent\tlabels"
  let gaps ← rows "draft_gaps.tsv" "parent\tleft\tright\tkind"
  let mut seen : Std.HashSet String := {}
  let mut counts : Std.HashMap String Nat := {}
  let mut found := #[]
  for line in data do
    let [level, parent, raw] := line.splitOn "\t" | throw (IO.userError "numbering columns")
    let depth := (parent.splitOn ":").length
    check (["조","항","호","목"][depth-1]? == some level && !seen.contains parent) parent
    seen := seen.insert parent
    let mut prev := (0,0)
    for token in raw.splitOn " " do
      let some n := parseLabel token | throw (IO.userError token)
      check (n.1 > 0 && display n == token) s!"label {parent} {token}"
      unless follows prev n do
        found := found.push s!"{parent}\t{display prev}\t{token}\tgap"
      prev := n
      counts := counts.insert level (counts.getD level 0 + 1)
  check (found == gaps && gaps == #["Cd\t51-5\t51-8\tgap","Vd\t52\t54\tgap"]) "label anomalies"
  check (data.size == 4083 && (["조","항","호","목"].map (counts.getD · 0)) ==
         [3485,6874,7138,962]) "label coverage"
  IO.println s!"PASS {data.size} numbering groups, 18459 labels, {found.size} jumps"

def checkRates : IO Unit := do
  let data ← rows "draft_rates.tsv" "right\tyear\tkrBase\tkrUnit\tenBase\tenUnit\tkrPDF\tenURL"
  let mut i := 0
  for (key,ko,en,file) in [("P",koP,enP,"161936831"), ("U",koU,enU,"161936837"),
                          ("D",koD,enD,"161936843"), ("DP",koDP,enDP,"161936843")] do
    let lhs := annual ko
    let rhs := annual en
    check (lhs == rhs) key
    for ((y,base,per),(_,b,p)) in lhs.zip rhs do
      let some row := data[i]? | throw (IO.userError key)
      let [kind,year,kr,ku,eu,ev,fl,_] := row.splitOn "\t" | throw (IO.userError row)
      check (key == kind && file == fl && [year,kr,ku,eu,ev] == [y,base,per,b,p].map toString) row
      i := i+1
  check (i == 80 && data.size == i) "rates coverage"
  IO.println s!"PASS {i} annual rate pairs"

def checkCalendar : IO Unit := do
  let data ← rows "draft_calendar.tsv" "event\topposition\tfirstSentence\tappeal\tguide"
  let mut i := 0
  let mut diffOpp := 0
  let mut diffApp := 0
  for y in [2021:2027] do
    for m in [1:13] do
      for d in [1:28] do
        let t : Day := ⟨y,m,d⟩
        let code := t.code
        let some row := data[i]? | throw (IO.userError "short calendar")
        let some vals := (row.splitOn "\t").mapM String.toNat? | throw (IO.userError row)
        let some results := [oppositionPeriod code, firstStatement, appealPeriod code,
                             appealGuide].mapM (deadline t) | throw (IO.userError row)
        check (vals == code :: results) row
        if results[0]? != results[1]? then diffOpp := diffOpp+1
        if results[2]? != results[3]? then diffApp := diffApp+1
        i := i+1
  check (data.size == 1944 && data.size == i && diffOpp > 0 && diffApp > 0) "calendar coverage"
  IO.println s!"PASS {i} calendar rows, differences in {diffOpp} opposition / {diffApp} appeal"

end Pine.DraftRun

def main : IO Unit := do
  Pine.DraftRun.checkLabels
  Pine.DraftRun.checkRates
  Pine.DraftRun.checkCalendar
