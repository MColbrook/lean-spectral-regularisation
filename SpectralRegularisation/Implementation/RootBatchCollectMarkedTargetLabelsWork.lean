module

public import SpectralRegularisation.Implementation.RootBatchStoredCoefficientLabelsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace NLARootBatch.Gather
open DeterministicSpectralRegularisation
theorem collect_original_labels_with_nodes (n:ℕ) (z:Fin n→ℂ) (score:Fin n→ℝ) (T:ℝ)
    (a:MachineState) (pc:a.pc=0) (dim:a.indices 131602=n) (width:a.indices 131603=2)
    (ls:a.indices 131604+2*n≤a.indices 31) (ns:a.indices 131605+2*n≤a.indices 31) (ss:a.indices 114011+2*n≤a.indices 31)
    (threshold:a.registers 114001=4*T) (tp:0≤T) (pos:∀ i,0≤score i)
    (table:∀ i:Fin n,NLAPolynomialDegree.readComplex a.memory (a.indices 114011) i.val=((score i^2:ℝ):ℂ))
    (enough:a.indices 107700≤(markedLabels score T).length)
    (lab:∀ i:Fin n,NLAPolynomialDegree.readComplex a.memory (a.indices 131604) i.val=(i.val:ℝ))
    (nodes:∀ i:Fin n,NLAPolynomialDegree.readComplex a.memory (a.indices 131605) i.val=z i):
    ∃ (t:ℕ) (f:MachineState) (ids:Fin (a.indices 107700)→Fin n),execute coefficientRowProgram t a=some f ∧ Halted coefficientRowProgram f ∧
      t≤8*n+57*a.indices 107700+17 ∧ Function.Injective ids ∧ f.indices 130857=a.indices 31 ∧
      f.indices 130858=a.indices 31+2*a.indices 107700 ∧ f.indices 31=a.indices 31+4*a.indices 107700 ∧
      (∀ i,4*T<score (ids i) ∧ NLAPolynomialDegree.readComplex f.memory (f.indices 130857) i.val=((ids i).val:ℝ) ∧
        NLAPolynomialDegree.readComplex f.memory (f.indices 130858) i.val=z (ids i)) ∧
      ∀ x,x<a.indices 31 → f.memory x=a.memory x:=by
  obtain ⟨ids,inj,len,mark⟩:=coefficient_row_labels a dim score T tp pos threshold table enough
  obtain ⟨t,f,go,hh,cost,p,q,top,_,lt,rt,mem⟩:=coefficient_rows a pc (by rwa [dim,width]) (by rwa [dim,width]) (by rwa [dim])
  rw [dim,width,len] at cost
  rw [width] at q top lt rt
  refine ⟨t,f,ids,go,hh,by omega,inj,p,q,by omega,?_,mem⟩
  intro i
  have bound:i.val<(coefficientLabels a).length:=by rw [len];exact i.isLt
  have l:=panel_complex_component (s:=1) lt i.val 0 bound (by decide)
  have r:=panel_complex_component (s:=1) rt i.val 0 bound (by decide)
  simp only [Nat.mul_one,Nat.add_zero,(mark i).1] at l r
  exact ⟨(mark i).2,l.trans (lab (ids i)),r.trans (nodes (ids i))⟩
end NLARootBatch.Gather
end
