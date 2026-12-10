module

public import SpectralRegularisation.Implementation.RootBatchGatherLoopWork
public import SpectralRegularisation.Implementation.RootBatchGatherLayoutWork

@[expose] public section

/-! Public sign ABI setup after gathering. The base address shifts the
ordinary sign machine to fresh RAM, and unit weights are generated
internally. Neither a sign choice nor an external weight table is used. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Gather
open DeterministicSpectralRegularisation NLANaturalIndexCode

def signArgs : List Assignment := [
  .add 0 130851 130864,.add 12 130850 130864,.add 24 130873 130864,.add 25 130876 130864,
  .add 26 130864 130864,.add 110900 130856 130864,.add 31 130859 130864]

def signState (s : MachineState) := run signArgs s

structure Ports (a s : MachineState) : Prop where
  m : s.indices 0=a.indices 107700
  n : s.indices 12=a.indices 0
  left : s.indices 24=leftBase (a.indices 0) (a.indices 107700)
  right : s.indices 25=rightBase (a.indices 0) (a.indices 107700)
  w : s.indices 26=0
  arena : s.indices 110900=a.indices 31
  frontier : s.indices 31=a.indices 31+rightBase (a.indices 0) (a.indices 107700)+2*a.indices 0*a.indices 107700

theorem sign_ports {a c : MachineState} (pr : Progress {init a with pc:=0} (a.indices 0) c) (pc : a.pc=0) :
    Ports a (signState {c with pc:=0}) := by
  obtain ⟨_,_,h⟩:=allocation a pc
  have ih (i : ℕ) (lo : 130800 ≤ i) (hi : i<130880) (ex : i≠130860) (e : i≠130861) :
      c.indices i=(init a).indices i:=pr.metadata i ⟨lo,ex,Or.inl hi⟩ e
  have zero : c.indices 130864=0:=(ih _ (by decide) (by decide) (by decide) (by decide)).trans h.zero
  have n := (ih 130850 (by decide) (by decide) (by decide) (by decide)).trans h.nword
  have m := (ih 130851 (by decide) (by decide) (by decide) (by decide)).trans h.mword
  have l := (ih 130873 (by decide) (by decide) (by decide) (by decide)).trans h.lVirtual
  have r := (ih 130876 (by decide) (by decide) (by decide) (by decide)).trans h.rVirtual
  have b := (ih 130856 (by decide) (by decide) (by decide) (by decide)).trans h.arena
  have f := (ih 130859 (by decide) (by decide) (by decide) (by decide)).trans h.frontier
  constructor <;> simp [signState,signArgs,run,applyAssignment,value,destination,zero,n,m,l,r,b,f]

theorem row_words {n m B src dst : ℕ} {a s : MachineState} {ids : List ℕ}
    (p : Panel s.memory a.memory (B+dst) src (2*n) ids) (length : ids.length=m) (i : Fin m) (j : Fin n) :
    let x:=NLAPolynomialDegree.readComplex a.memory src (n*(ids.getD i.val 0)+j.val)
    (NLAMemoryBaseCompiler.logicalView B s).memory (dst+2*(n*i.val+j.val))=x.re ∧
    (NLAMemoryBaseCompiler.logicalView B s).memory (dst+2*(n*i.val+j.val)+1)=x.im := by
  dsimp only
  have ix : i.val < ids.length:=by rw [length];exact i.isLt
  have jm:=j.isLt
  have re:=p i.val ix (2*j.val) (by omega)
  have im:=p i.val ix (2*j.val+1) (by omega)
  change s.memory (B+(dst+2*(n*i.val+j.val)))=a.memory (src+2*(n*(ids.getD i.val 0)+j.val)) ∧
    s.memory (B+(dst+2*(n*i.val+j.val)+1))=a.memory (src+2*(n*(ids.getD i.val 0)+j.val)+1)
  constructor
  · convert re using 2 <;> ring
  · convert im using 2 <;> ring

end NLARootBatch.Gather
end
