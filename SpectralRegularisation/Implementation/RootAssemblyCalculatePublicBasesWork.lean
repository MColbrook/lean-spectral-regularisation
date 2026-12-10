module


public import SpectralRegularisation.Implementation.RootAssemblyBasisFileCalculationWork
public import SpectralRegularisation.Implementation.RootAssemblyPublishCalculatedBasesWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyBasisFile
open DeterministicSpectralRegularisation NLARootAssemblyBasisWrite NLARootAssemblyPaddedBasis NLAMatrixMemoryRefinement NLABalancedRecoveryStageSequence

def calculateAndStore:=sequenceProgram assembleBases publishBases

/-- The actual matrix arithmetic and final copies give the two parent
bases at the contiguous packet locations. Every earlier word, including
the original eigenvalue list, survives all writes. -/
theorem calculate_and_store {n base:ℕ} (s:MachineState) (layout:Layout n base s) (hn:0<n)
    (vals:Fin n→ℂ) (apart:Function.Injective vals)
    (diag:contents n base s 16=Matrix.diagonal vals) (ones:contents n base s 17=fun _ _=>1)
    (eye:contents n base s 18=1)
    (next:s.indices 150137=s.indices 150136+2*(n*n)) (room:s.indices 150137+2*(n*n)≤base):
    let M:=contents n base s
    let H:=dividedMatrix vals (M 1*M 4*M 2)
    ∃ t f,execute calculateAndStore t {s with pc:=0}=some f ∧ Halted calculateAndStore f ∧
      t≤700*(n+1)^3+390 ∧
      readMatrix f.memory (s.indices 150136) n=M 5*(M 0+M 2+M 0*H) ∧
      readMatrix f.memory (s.indices 150137) n=(M 1+M 3-H*M 3)*M 6 ∧
      (∀ z,z<s.indices 150136 → f.memory z=s.memory z) ∧
      (∀ i,60600≤ i → f.indices i=s.indices i) ∧ (∀ i,210≤ i → f.registers i=s.registers i):=by
  intro M H
  obtain ⟨t,g,ex,hg,ct,value,external,idx,reg⟩:=assemble_bases s layout hn vals apart diag ones eye
  have cfg:Layout n base g:=⟨(idx _ (by decide)).trans layout.dimension,fun i=>(idx _ (by dsimp [key];omega)).trans (layout.pointers i)⟩
  have y:g.indices 150136=s.indices 150136:=idx _ (by decide)
  have z:g.indices 150137=s.indices 150137:=idx _ (by decide)
  obtain ⟨u,f,ey,hf,cu,right,left,frame,id,re⟩:=publish_bases g cfg (by rwa [y,z]) (by rwa [z])
  have full:=execute_sequence _ _ {s with pc:=0} g f _ _ ex hg ey
  have work:=assembled_clock n
  obtain ⟨r,l⟩:=assembled_values vals M
  refine ⟨_,_,full,halted_sequence _ _ _ hf,?_,?_,?_,?_,?_,?_⟩
  · nlinarith [Nat.zero_le n,Nat.zero_le (n*n),Nat.zero_le (n*n*n)]
  · change readMatrix f.memory (s.indices 150136) n=_
    rw [y,value] at right
    exact right.trans r
  · change readMatrix f.memory (s.indices 150137) n=_
    rw [z,value] at left
    exact left.trans l
  · intro j low
    exact (frame _ (Or.inl (by rwa [y]))).trans (external _ (Or.inl (by omega)))
  · intro i hi;exact (id i (by omega)).trans (idx i hi)
  · intro i hi;exact (re i (by omega)).trans (reg i hi)

end NLARootAssemblyBasisFile
end
