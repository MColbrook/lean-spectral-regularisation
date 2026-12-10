module

public import SpectralRegularisation.Implementation.RootBatchChosenScaleCofactorDivisionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation

/-- The same dyadic word normalizes the sampled node vectors and is also small
enough relative to the true root vectors for the selected-sign gain theorem. -/
theorem divide_and_normalize_selected (left : Bool) (a : MachineState) (pc : a.pc=0) (B : ℕ) (exp : a.indices 140=B)
    (rootNorm nodeNorm : ℝ) (pos : 0<rootNorm) (near : 399*rootNorm/400≤nodeNorm ∧ nodeNorm≤401*rootNorm/400)
    (estimated : 19*nodeNorm^2/20≤a.memory (a.indices 132699) ∧ a.memory (a.indices 132699)≤21*nodeNorm^2/20)
    (span : (1/2:ℝ)^B<lowerLength (Real.sqrt (a.memory (a.indices 132699))))
    (live : compactRowBase a left+2*a.indices 143000≤a.indices 125) :
    ∃ t f P,execute (scaleAndDivide left) t a=some f ∧ Halted (scaleAndDivide left) f ∧
      t≤56*(Nat.clog 2 (B+6)+1)+18*a.indices 143000+56 ∧ f.registers 132605=P ∧ isBinaryScale P ∧
      0<P ∧ nodeNorm/P≤2 ∧ P≤4*rootNorm ∧
      (∀ j<a.indices 143000,NLAPolynomialDegree.readComplex f.memory (compactRowBase a left) j=
        NLAPolynomialDegree.readComplex a.memory (compactRowBase a left) j/(P:ℂ)) ∧
      ∀ x,x<a.indices 125 → (x<compactRowBase a left ∨ compactRowBase a left+2*a.indices 143000≤x) → f.memory x=a.memory x:=by
  have positive : 0<nodeNorm:=by linarith [near.1]
  obtain ⟨t,f,p,go,hh,ct,read,dy,lo,hi,words,old⟩:=divide_by_selected_norm left a pc B exp nodeNorm nodeNorm positive positive.le
    ⟨by linarith,by linarith⟩ estimated span live
  have pp : 0<p:=by linarith
  exact ⟨t,f,p,go,hh,ct,read,dy,pp,(div_le_iff₀ pp).mpr (by linarith),by linarith [near.2],words,old⟩
end NLARootBatch.Packed
end
