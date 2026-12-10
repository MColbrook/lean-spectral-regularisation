module

public import SpectralRegularisation.Implementation.RootBatchExactNearPoleCoordinateWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLAOrdinaryComplexDotProgram NLAOrdinaryComplexDotInvariant NLAOrdinaryComplexDotExecution NLANodewiseQuotient
theorem off_pole_cell_full_frame (s : MachineState) (pc : s.pc=0) (z pole : ℂ)
    (zw : complexWord s.memory (s.indices 16)=z) (pw : complexWord s.memory (s.indices 17)=pole)
    (zspan : s.indices 16+2≤s.indices 15) (pspan : s.indices 17+2≤s.indices 15) (apart : z≠pole) :
    ∃ f,execute measuredOffPoleCell 37 s=some f ∧ Halted measuredOffPoleCell f ∧
      complexWord f.memory (s.indices 18)=numeratorWord s/(z-pole) ∧
      (∀ x,x≠s.indices 15 → x≠s.indices 15+1 → x≠s.indices 18 → x≠s.indices 18+1 → f.memory x=s.memory x) := by
  obtain ⟨ex,hh,value,frame⟩:=combine_words s pc
  let b:={combined s with pc:=0}
  have keep (i : ℕ) (bound : i+2≤s.indices 15) : complexWord b.memory i=complexWord s.memory i:=by
    apply Complex.ext
    · exact frame i (Or.inl (by omega))
    · exact frame (i+1) (Or.inl (by omega))
  have i15 : b.indices 15=s.indices 15:=by simp [b,combined]
  have i16 : b.indices 16=s.indices 16:=by simp [b,combined]
  have i17 : b.indices 17=s.indices 17:=by simp [b,combined]
  have i18 : b.indices 18=s.indices 18:=by simp [b,combined]
  have rz : complexWord b.memory (b.indices 16)=z:=by rw [i16];exact (keep _ zspan).trans zw
  have rp : complexWord b.memory (b.indices 17)=pole:=by rw [i17];exact (keep _ pspan).trans pw
  obtain ⟨f,run,h,_,data,unchanged,_,_⟩:=quotientProgram_correct b rfl (by rw [rz,rp];exact apart)
  rw [i18,i15,rz,rp] at data
  rw [show complexWord b.memory (s.indices 15)=numeratorWord s from value] at data
  exact ⟨_,execute_sequence _ _ _ _ _ _ _ ex hh run,halted_sequence _ _ _ h,data,
    fun x h1 h2 h3 h4=>(unchanged x (by rw [i18];exact h3) (by rw [i18];exact h4)).trans (frame x (by omega))⟩

theorem exact_selected_coordinate_full_frame (a : MachineState) (pc : a.pc=0)
    (z pole : ℂ) (node : complexWord a.memory (a.indices 132501)=z)
    (refnode : complexWord a.memory (a.indices 132502)=pole) (apart : z≠pole)
    (zs : a.indices 132501+2≤a.indices 17) (ps : a.indices 132502+2≤a.indices 17) :
    ∃ f,execute exactSelectedCoordinate (18*a.indices 0+45) a=some f ∧ Halted exactSelectedCoordinate f ∧
      complexWord f.memory (a.indices 132503)=prefixValue a (a.indices 0)/(z-pole) ∧
      (∀ x,x≠a.indices 17 → x≠a.indices 17+1 → x≠a.indices 132503 → x≠a.indices 132503+1 → f.memory x=a.memory x) := by
  obtain ⟨b,ex,h,_,dot,mem,ix,_⟩:=dotProgram_correct a pc
  let prep:={b with pc:=0}
  let inter:=run exactQuotientArgs prep
  let c:={inter with pc:=0}
  obtain ⟨ee,hh,_⟩:=program_correct exactQuotientArgs prep rfl
  have ports : c.indices 15=a.indices 17 ∧ c.indices 16=a.indices 132501 ∧
      c.indices 17=a.indices 132502 ∧ c.indices 18=a.indices 132503:=by
    simp [c,inter,prep,run,exactQuotientArgs,applyAssignment,destination,value,ix 17 (by decide),
      ix 132501 (by decide),ix 132502 (by decide),ix 132503 (by decide)]
  obtain ⟨p15,p16,p17,p18⟩:=ports
  have cm : c.memory=b.memory:=run_memory _ _
  have located (j : ℕ) (lim : j+2≤a.indices 17) : complexWord c.memory j=complexWord a.memory j:=by
    rw [cm];apply Complex.ext
    · exact mem j (Or.inl (by omega))
    · exact mem (j+1) (Or.inl (by omega))
  have zr : complexWord c.memory (c.indices 16)=z:=by rw [p16];exact (located _ zs).trans node
  have pr : complexWord c.memory (c.indices 17)=pole:=by rw [p17];exact (located _ ps).trans refnode
  have numer : complexWord c.memory (c.indices 15)=prefixValue a (a.indices 0):=by
    rw [p15,cm]
    simpa only [complexWord,NLAPolynomialDegree.readComplex,Nat.mul_zero,Nat.add_zero] using dot
  obtain ⟨g,quot,stop,_,val,frame,_,_⟩:=quotientProgram_correct c rfl (by rw [zr,pr];exact apart)
  rw [p18,numer,zr,pr] at val
  have tail:=execute_sequence _ _ _ _ _ _ _ ee hh quot
  have htail:=halted_sequence (program exactQuotientArgs) quotientProgram g stop
  have all:=execute_sequence _ _ _ _ _ _ _ ex h tail
  refine ⟨_,?_,halted_sequence _ _ _ htail,val,?_⟩
  · have cost : 18*a.indices 0+12+1+(exactQuotientArgs.length+1+26)=18*a.indices 0+45:=by
      change 18*a.indices 0+12+1+(5+1+26)=_;omega
    simpa only [exactSelectedCoordinate,cost] using all
  · intro x h1 h2 h3 h4
    exact (frame x (by rw [p18];omega) (by rw [p18];omega)).trans ((congrFun cm x).trans (mem x (by omega)))

end NLARootBatch.Packed
end
