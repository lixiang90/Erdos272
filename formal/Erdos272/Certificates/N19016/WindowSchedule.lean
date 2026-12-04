module

public import Erdos272.Certificates.N19016.WindowCertificate
public meta import Lean

/- Each line states a last ground and its population bands. The kernel checks
   each ground strip separately. Consecutive strips join at exactly last+1. -/
public meta section
namespace JSP233.WindowSchedule
open Lean

syntax groundStrip := num " => " term
syntax "windowSchedule " ident " for " num " from " num " to " num " [" groundStrip,+ "]" : command

macro_rules
  | `(command| windowSchedule $name:ident for $m:num from $first:num to $last:num [$entries:groundStrip,*]) => do
    let mut a := first.getNat
    let mut commands : Array Command := #[]
    let mut level : Array Term := #[]
    let win := mkIdent `JSP233.PopulationRanges20258.Win
    let strip := mkIdent `JSP233.WindowCertificate.strip
    let short := mkIdent `JSP233.PopulationRanges20258.short
    let join := mkIdent `JSP233.PopulationRanges20258.join_ground
    for entry in entries.getElems do
      let `(groundStrip| $b:num => $rows:term) := entry | Macro.throwUnsupported
      if b.getNat < a || last.getNat < b.getNat then
        Macro.throwErrorAt b "ground endpoint outside schedule"
      let part := mkIdent (name.getId.appendAfter s!"_at{a}")
      commands := commands.push (← `(command| private theorem $part : $win $m $(quote a) $b :=
        $strip (by decide) (by decide) $rows (by decide +kernel)))
      level := level.push (← `($part))
      a := b.getNat+1
    if a ≤ last.getNat then
      let part := mkIdent (name.getId.appendAfter "_end")
      commands := commands.push (← `(command| private theorem $part : $win $m $(quote a) $last :=
        $short (by decide) (by decide)))
      level := level.push (← `($part))
    while level.size > 1 do
      let mut next := #[]
      for i in [:level.size/2] do
        next := next.push (← `($join $(level[2*i]!) $(level[2*i+1]!)))
      if level.size%2 == 1 then next := next.push level.back!
      level := next
    commands := commands.push (← `(command| theorem $name : $win $m $first $last := $(level[0]!)))
    return mkNullNode (commands.map (·.raw))
end JSP233.WindowSchedule
