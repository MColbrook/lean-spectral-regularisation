module

public import SpectralRegularisation.Implementation.RootGeneralGeneratorLeftWork

@[expose] public section

/-! The two thin-by-dense calls use ordinary stored matrix multiplication.
The constant bottom row is written in the immediately following interval. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralGenerator
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLARootGeneralAuxiliaryLayout
  NLARootGeneralAuxiliaryProduct NLAFFTClientCauchyDenseCanonicalData NLAStructuredCorrection
  NLARootGeneralAuxiliaryInputs NLAFFTClientStoredCandidatePrefix

theorem right_top {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    {g : Layout} (s : MachineState) (pc : s.pc=0) (b : ThinBook g s)
    (Y U : CMatrix g.n) (row : rawMatrix s.memory g.ones 1 g.n=onesRow g.n)
    (middle : rawMatrix s.memory g.coordinates g.n g.n=Y*U) :
    ∃ t f,Step (NLARootGeneralAuxiliaryRight.program scheme 7 19 14 24)
      (7+NLASkinnyDenseProgram.rootClock q R g.n 1) g.rightTop s f t ∧
      rawMatrix f.memory g.rightTop 1 g.n=onesRow g.n*Y*U := by
  have h := NLARootGeneralAuxiliaryRight.arg_values 7 19 14 24 s
  rw [b.order,b.one,b.coordinates,b.ones,b.rightTop] at h
  obtain ⟨t,f,he,hh,ht,w,hm,hi,hr⟩:=NLARootGeneralAuxiliaryRight.multiply scheme hq 7 19 14 24 s pc h
  exact ⟨t,f,⟨he,hh,ht,hm,fun i hi'=>hi i (by omega),fun i hi'=>hr i (by omega)⟩,
    by rw [w,row,middle,Matrix.mul_assoc]⟩

theorem right_middle {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    {g : Layout} (s : MachineState) (pc : s.pc=0) (b : ThinBook g s)
    (U : CMatrix g.n) (G : Matrix (Fin g.r) (Fin g.n) ℂ)
    (gen : rawMatrix s.memory g.gen g.r g.n=G) (upper : rawMatrix s.memory g.cauchy g.n g.n=U) :
    ∃ t f,Step (NLARootGeneralAuxiliaryRight.program scheme 1 18 5 25)
      (7+NLASkinnyDenseProgram.rootClock q R g.n g.r) g.rightBlock s f t ∧
      rawMatrix f.memory g.rightBlock g.r g.n=G*U := by
  have h:=NLARootGeneralAuxiliaryRight.arg_values 1 18 5 25 s
  rw [b.order,b.rank,b.cauchy,b.gen,b.rightBlock] at h
  obtain ⟨t,f,he,hh,ht,w,hm,hi,hr⟩:=NLARootGeneralAuxiliaryRight.multiply scheme hq 1 18 5 25 s pc h
  exact ⟨t,f,⟨he,hh,ht,hm,fun i hi'=>hi i (by omega),fun i hi'=>hr i (by omega)⟩,
    by rw [w,gen,upper]⟩

theorem fill_row {g : Layout} (s : MachineState) (pc : s.pc=0) (b : Book g s) (port : ℕ) :
    ∃ t f,Step (tableProgram 0 0 port 1 NLAComplexConstantFill.fillProgram)
      (13+(6*g.n+4)) (bank s port) s f t ∧
      rawMatrix f.memory (bank s port) 1 g.n=onesRow g.n := by
  obtain ⟨c,ec,hc,cfg⟩:=configure 0 0 port 1 s pc
  have one : (⟨c.registers 8,c.registers 9⟩:ℂ)=1 := by
    apply Complex.ext <;> simp [cfg.real_part,cfg.imag_part]
  obtain ⟨f,ex,hh,_,wr,mem,idx,regs⟩:=ones_stage g.n (bank s port) {c with pc:=0} rfl
    (cfg.count_eq.trans b.order) cfg.fill_eq one
  have hr:=finish_table _ ec hc cfg ex hh le_rfl mem
    (fun i hi=>idx i (by omega)) (fun i _=>congrFun regs i)
  exact ⟨_,_,⟨hr.execution,hr.halted,hr.clock,fun x hx=>hr.memory x (Or.inl hx),hr.indices,hr.reals⟩,wr⟩

end NLARootGeneralGenerator
end
