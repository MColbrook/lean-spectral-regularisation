module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetSingletonAxisWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetDecodedAxisWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry
theorem first_rank_unique {k h:ℕ}{x:Fin k→ℂ}{I:GridKey}{l u m v:ℕ}
    (left:LocatedRange x h I l u)(right:LocatedRange x h I m v)(live:l<u):l=m:=by
  have active:=left.occupied.mp live
  have mv:=right.occupied.mpr active
  let i:Fin k:=⟨l,lt_of_lt_of_le live left.cap⟩
  let j:Fin k:=⟨m,lt_of_lt_of_le mv right.cap⟩
  have k1:=(left.exactly i).mp ⟨le_rfl,live⟩
  have k2:=(right.exactly j).mp ⟨le_rfl,mv⟩
  exact Nat.le_antisymm ((left.exactly j).mpr k2).1 ((right.exactly i).mpr k1).1
structure AxisEquivalent (a b:Axis):Prop where
  offset:a.offset=b.offset
  count:a.count=b.count
  active:a.active=b.active
  level:a.level=b.level
  first:0<a.active → a.first=b.first
theorem taylor_axes_same {k T h q cap j l u m v bit bit':ℕ}{x:Fin k→ℂ}{z:ℂ}{I:GridKey}
    (one:LocatedRange x h I l u)(two:LocatedRange x h I m v)(on:bit=1 ↔ I∈acceptedKeys x z T h)
    (on':bit'=1 ↔ I∈acceptedKeys x z T h)(binary:bit=0 ∨ bit=1)(binary':bit'=0 ∨ bit'=1):
    AxisEquivalent (taylorAxis h k q cap j l bit) (taylorAxis h k q cap j m bit'):=by
  have iff : bit=1 ↔ bit'=1 := on.trans on'.symm
  have eq:bit=bit':=by rcases binary with a|a <;> rcases binary' with b|b <;>omega
  subst bit'
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro live
  have b1:bit=1:=by
    rcases binary with b|b
    · simp [taylorAxis,b] at live
    · exact b
  have hit:=on.mp b1
  obtain ⟨i,_,key⟩:=Finset.mem_image.mp hit
  have lm:=first_rank_unique one two (one.occupied.mpr ⟨i,key⟩)
  rw [lm]
end NLARootBatch.LocalTarget
end
