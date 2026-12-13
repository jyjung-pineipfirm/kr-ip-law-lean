import Models

/-! Kernel-checked models are in Models. This executable checks the frozen structural
    projection and its expected observations. It does not parse natural language. -/
open Pine
abbrev Registry := Std.HashMap String String

def ensure (p : Bool) (why : String) : IO Unit :=
  unless p do throw (IO.userError why)

def table (name : String) (columns : Nat) : IO (Array (Array String)) := do
  let raw ← IO.FS.lines name
  ensure (raw.size > 1) s!"empty table: {name}"
  let mut data := #[]
  for line in raw.extract 1 raw.size do
    let v := (line.splitOn "\t").toArray
    ensure (v.size == columns) s!"wrong column count in {name}"
    data := data.push v
  return data

def classify (db : Registry) (target : String) : String :=
  db.getD target "missing"

def requiredEdges : List (String × String) :=
  [("Pr:114:3:0", "P:203:3:1"), ("Ur:15:3:0", "P:203:3:1"),
   ("Pr:114:3:0", "F:2:1:11"), ("Ur:15:3:0", "F:3:1:9"),
   ("F:2:1:11", "P:203:2:0"), ("F:3:1:9", "P:203:2:0"),
   ("Pr:16:1:1", "P:203:3:1"), ("Pr:16:1:3", "P:203:3:2"),
   ("Gr:68:0:0", "G:54:0:0"), ("Gr:68:0:0", "G:55:0:0"),
   ("Gr:68:0:0", "G:60:1:0"), ("P:201:1:0", "a2(xi)"), ("U:35:1:0", "a2(xi)"),
   ("Pr:114-2:1:0", "r20.3(b)(ii)"), ("Pr:114-2:1:0", "r20.5bis(d)"),
   ("F:10:3:1", "rtax.4(c)"), ("F:10:2:2", "r57.3(c)"),
   ("Pr:113:0:0", "r17.1(b-bis)"), ("P:214:1:2", "a25(1)(b)")]

def main : IO Unit := do
  let mut db : Registry := {}
  for row in ← table "nodes.tsv" 2 do
    let k := row[0]!
    let v := row[1]!
    ensure (!db.contains k && ["live","deleted","moved"].contains v) s!"bad node {k} {v}"
    db := db.insert k v
  let mut roles : Std.HashMap String Nat := {}
  for row in ← table "roles.tsv" 3 do
    let k := row[0]!
    let p := ((k.splitOn ":")[2]!).toNat?.getD 0
    ensure (k == s!"P:203:{p}:0" && !roles.contains k && classify db k == "live") s!"bad role id {k}"
    let observed : Role ← match (row[1]!,row[2]!) with
      | ("1", "0") => pure .order
      | ("0", "1") => pure .translationException
      | _ => throw (IO.userError s!"ambiguous role {k}")
    ensure (decide (role203 p = observed)) s!"role changed: {k}"
    roles := roles.insert k p
  ensure (roles.size == 2 && roles.contains "P:203:2:0" && roles.contains "P:203:3:0") "role coverage"
  let mut found : Array String := #[]
  let mut edges : Std.HashSet (String × String) := {}
  let mut positions : Std.HashSet (String × String × String × Bool) := {}
  let mut priced : Std.HashSet String := {}
  let mut timed : Std.HashSet String := {}
  let mut internal := 0
  let mut domestic := 0
  let mut pct := 0
  let mut semantic := 0
  for row in ← table "references.tsv" 6 do
    let src := row[0]!
    let dst := row[5]!
    let isPct := row[4]! == "pct"
    let loc := (src,row[1]!,row[2]!,isPct)
    ensure (!positions.contains loc && classify db src == "live") s!"bad source {src}"
    positions := positions.insert loc
    edges := edges.insert (src,dst)
    if ["F:10:1:6", "F:10:1:6-2", "F:10:1:6-3"].contains src then
      priced := priced.insert dst
    if src == "F:10:2:4" then timed := timed.insert dst
    let status := classify db dst
    if row[4]! == "internal" then
      ensure ((src.splitOn ":").take 2 == (dst.splitOn ":").take 2) s!"wrong article {src}"
      internal := internal + 1
    if isPct then pct := pct + 1 else domestic := domestic + 1
    if status != "live" then
      found := found.push s!"{src} {dst} {status}"
    if ["F:2:1:11", "F:3:1:9"].contains src && dst.startsWith "P:203:" then
      let some p := roles[dst]? | throw (IO.userError s!"unknown role {dst}")
      if !(orderMatch p) then
        found := found.push s!"{src} {dst} role"
        semantic := semantic + 1
  for e in requiredEdges do
    ensure (edges.contains e) s!"expected reference not present: {e.1} -> {e.2}"
  for k in ["F:6:1:2","F:6:1:3","F:6:1:4","F:6:1:5","F:6:1:9",
            "W:114:1:8","Xd:37:0:0","P:203:3:1","r49.4","r16bis.2","r58bis.2",
            "Wr:56:1:0","Wr:56:2:0","Wr:56:3:0","a22(3)","a39(1)","r57.3","r58.1","r49.6"] do
    ensure (classify db k == "live") s!"control missing: {k}"
  let onlyPriced := priced.toList.filter (fun key => !timed.contains key)
  ensure (priced.size == 3 && timed.size == 2 && onlyPriced == ["Pr:106-14:5:0"] &&
          timed.contains "Pr:106-14:1:0" && timed.contains "Pr:106-39:1:0" &&
          edges.contains ("Pr:106-14:5:0", "r40bis.1")) "additional fee comparison changed"
  IO.println "B4: 3 price references, 2 time references, difference Pr:106-14:5:0 -> r40bis.1"
  let expected ← table "review.tsv" 4
  let expectedRows := expected.map fun r => s!"{r[0]!} {r[1]!} {r[2]!}"
  IO.println s!"nodes {db.size} | domestic {domestic} | PCT {pct} | structural flags {found.size-semantic} | role flags {semantic}"
  for line in found do IO.println line
  ensure (db.size == 18144 && domestic == 10365 && internal == 3209 && pct == 145) "coverage changed"
  ensure (found.size == 13 && semantic == 2 && found.qsort (· < ·) == expectedRows.qsort (· < ·))
    "review set changed"
  let mut casesSeen : Std.HashSet String := {}
  for r in ← table "former.tsv" 10 do
    let k := r[0]!
    let target := r[1]!
    ensure (!casesSeen.contains k && ["A1","A2","A3","A4"].contains k &&
            expected.any (fun e => e[3]! == k && e[1]! == target)) s!"history key {k}"
    casesSeen := casesSeen.insert k
    let now := classify db target
    let current : State ← match now with
      | "live" => pure .live
      | "deleted" => pure .deleted
      | "missing" => pure .missing
      | _ => throw (IO.userError s!"unexpected state {now}")
    ensure (r[4]! == "live" && r[5]! == now && r[6]! == "1" && r[7]! == "0" &&
            changed .live current (r[6]! == "1") (r[7]! == "1")) s!"historical witness {k}"
  ensure (casesSeen.size == 4) "historical coverage"
  IO.println "Historical controls: 4"
  IO.println "PASS: observations reproduced. Review flags remain open."
