module

public import SpectralRegularisation.Implementation.RootStoredColumnDivisionCacheWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootStoredColumnDivision
open DeterministicSpectralRegularisation NLANaturalIndexCode

structure TransposeResult (r c src fac u v a b : ℕ) (o s t : MachineState) : Prop where
  cache : Cache r c src fac o t
  frame : Frame r c o t
  words : ∀ j : Fin v,∀ i : Fin u,NLAPolynomialDegree.readComplex t.memory b (j.val*u+i.val)=
    NLAPolynomialDegree.readComplex s.memory a (i.val*v+j.val)
  memory : ∀ x,x < b ∨ b+2*u*v ≤ x → t.memory x=s.memory x

theorem transpose_stage (r c src fac u v a b : ℕ) (o s : MachineState)
    (hc : Cache r c src fac o s) (hf : Frame r c o s)
    (hi : NLAOrdinaryRectangularTransposeData.Inputs u v a b s)
    (hs : NLAOrdinaryRectangularTransposeData.Separated u v a b)
    (hb : o.indices 31 ≤ b) (he : b+2*u*v ≤ endBase r c (o.indices 31)) :
    ∃ ticks t,execute NLAOrdinaryRectangularTransposeProgram.transposeProgram ticks {s with pc:=0}=some t ∧
      Halted NLAOrdinaryRectangularTransposeProgram.transposeProgram t ∧
      ticks ≤ NLAOrdinaryRectangularTransposeProgram.transposeClock u v ∧ TransposeResult r c src fac u v a b o s t := by
  have hi' : NLAOrdinaryRectangularTransposeData.Inputs u v a b {s with pc:=0}:={hi with}
  obtain ⟨ticks,t,hex,hh,_,ht,_,_,_,_,hw,hm,hidx,hr⟩:=
    NLAOrdinaryRectangularTransposeExecution.transposeProgram_correct u v a b hs {s with pc:=0} rfl hi'
  refine ⟨ticks,t,hex,hh,ht,?_,?_,?_,hm⟩
  · exact cache_transfer hc (fun i h=>hidx i (by unfold Protected at h; omega))
  · apply frame_extend hf
    · intro x hx
      exact hm x (by omega)
    · intro i h
      exact hidx i (by unfold Outside at h; omega)
    · intro i h
      exact hr i (by omega)
  · intro j i
    simpa only [NLAToomStridedGather.complexWord,NLAPolynomialDegree.readComplex,Nat.mul_comm] using
      hw j.val j.isLt i.val i.isLt

theorem divide_stage (r c src fac : ℕ) (o s : MachineState)
    (hc : Cache r c src fac o s) (hf : Frame r c o s)
    (hi : NLARootStoredRowDivision.Inputs c r (o.indices 31+2*c) fac s)
    (hsep : fac+2*c ≤ o.indices 31) (hpos : ∀ j : Fin c,0 < o.memory (fac+2*j.val)) :
    ∃ ticks t,execute NLARootStoredRowDivision.program ticks {s with pc:=0}=some t ∧
      Halted NLARootStoredRowDivision.program t ∧ ticks ≤ NLARootStoredRowDivision.clock c r ∧
      Cache r c src fac o t ∧ Frame r c o t ∧
      ∀ j : Fin c,∀ i : Fin r,
        NLAPolynomialDegree.readComplex t.memory (o.indices 31+2*c) (j.val*r+i.val)=
        NLAPolynomialDegree.readComplex s.memory (o.indices 31+2*c) (j.val*r+i.val)/
          ((o.memory (fac+2*j.val):ℝ):ℂ) := by
  have hF (j : Fin c) : s.memory (fac+2*j.val)=o.memory (fac+2*j.val) :=
    hf.memory _ (Or.inl (by have hj:=j.isLt; omega))
  have hi' : NLARootStoredRowDivision.Inputs c r (o.indices 31+2*c) fac {s with pc:=0}:={hi with}
  obtain ⟨ticks,t,hex,hh,ht,_,h⟩:=NLARootStoredRowDivision.program_correct c r _ fac {s with pc:=0} rfl hi'
    (by omega) (fun j=>by change 0 < s.memory _; rw [hF];exact hpos j)
  refine ⟨ticks,t,hex,hh,ht,?_,?_,?_⟩
  · exact cache_transfer hc (fun i hp=>h.indices i (by unfold Protected at hp; omega)
      (Or.inr (by unfold Protected at hp; omega)))
  · apply frame_extend hf
    · intro x hx
      apply h.memory
      dsimp only [endBase,outputBase] at hx
      rw [Nat.mul_comm c r]
      omega
    · intro i hp
      exact h.indices i (by unfold Outside at hp; omega) hp.2.1
    · exact h.reals
  · intro j i
    simpa only [hF] using h.words j i

end NLARootStoredColumnDivision
end
