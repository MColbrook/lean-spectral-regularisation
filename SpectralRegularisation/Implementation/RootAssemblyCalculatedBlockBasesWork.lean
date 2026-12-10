module


public import SpectralRegularisation.Implementation.RootAssemblyCalculatePublicBasesWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyBasisFile
open Matrix DeterministicSpectralRegularisation NLARootAssemblyPaddedBasis NLAMatrixMemoryRefinement

/-- Under the identified retained and child operands, the stored public
basis matrices are precisely the two block formulas, in the coordinates
used to state the mathematical parent lift. -/
theorem stored_block_bases {m d n base:ℕ} (s:MachineState) (layout:Layout n base s) (hn:0<n)
    (vals:Fin n→ℂ) (apart:Function.Injective vals)
    (diag:contents n base s 16=Matrix.diagonal vals) (ones:contents n base s 17=fun _ _=>1)
    (eye:contents n base s 18=1)
    (next:s.indices 150137=s.indices 150136+2*(n*n)) (room:s.indices 150137+2*(n*n)≤base)
    (q:Fin m ⊕ Fin d ≃ Fin n) (X W:CMatrix m) (U V:CMatrix d) (v:Fin m→ℂ) (w:Fin d→ℂ)
    (rx:(contents n base s 0).submatrix q q=retained X) (rw':(contents n base s 1).submatrix q q=retained W)
    (eu:(contents n base s 2).submatrix q q=exceptional U) (ev:(contents n base s 3).submatrix q q=exceptional V)
    (spec:vals ∘ q=Sum.elim v w):
    let M:=contents n base s
    let T:=(M 4).submatrix q q
    let D:Matrix (Fin m) (Fin d) ℂ:=fun i j=>(W*T.toBlocks₁₂*U) i j/(w j-v i)
    ∃ t f,execute calculateAndStore t {s with pc:=0}=some f ∧ Halted calculateAndStore f ∧
      t≤700*(n+1)^3+390 ∧
      (readMatrix f.memory (s.indices 150136) n).submatrix q q=
        (M 5).submatrix q q*fromBlocks X (X*D) 0 U ∧
      (readMatrix f.memory (s.indices 150137) n).submatrix q q=
        fromBlocks W (-(D*V)) 0 V*(M 6).submatrix q q ∧
      (∀ z,z<s.indices 150136 → f.memory z=s.memory z) ∧
      (∀ i,60600≤ i → f.indices i=s.indices i) ∧ (∀ i,210≤ i → f.registers i=s.registers i):=by
  intro M T D
  obtain ⟨t,f,ex,hf,ct,right,left,mem,idx,reg⟩:=calculate_and_store s layout hn vals apart diag ones eye next room
  have formulas:=parent_products_reindexed q (M 5) (M 6) (M 4) (M 0) (M 1) (M 2) (M 3) vals X W U V v w rx rw' eu ev spec
  refine ⟨_,_,ex,hf,ct,?_,?_,mem,idx,reg⟩
  · rw [right]
    exact formulas.1
  · rw [left]
    exact formulas.2

end NLARootAssemblyBasisFile
end
