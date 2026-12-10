module

public import SpectralRegularisation.Implementation.RootBatchPencilPackFieldsWork
public import SpectralRegularisation.Implementation.RootBatchPencilPackArenaWork

@[expose] public section

/-! Typed interfaces for the five ordinary record-bank packing calls. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Log.Pack
open DeterministicSpectralRegularisation NLAFFTClientReferenceCauchyPencilCharpolyValues

structure PackStep (prog : Program) (cap frontier : ℕ) (s f : MachineState) (ticks : ℕ) : Prop where
  execute : DeterministicSpectralRegularisation.execute prog ticks s=some f
  halt : Halted prog f
  cost : ticks≤cap
  liveMemory : ∀ i,i<frontier → f.memory i=s.memory i
  nat : ∀ i : ℕ, 128000 ≤ i → (i<131210 ∨ 131215 < i) → f.indices i=s.indices i
  real : ∀ i : ℕ, 32 ≤ i → f.registers i=s.registers i

theorem PackStep.ports {a : Arena} {prog cap frontier s f t} (e : PackStep prog cap frontier s f t) (ps : a.Ports s) :
    a.Ports f:=a.ports_frame ps (fun i lo hi=>e.nat i (by omega) (by omega))

theorem Arena.weights (a : Arena) (s : MachineState) (pc : s.pc=0) (ps : a.Ports s) :
    ∃ t f,PackStep (panelCode .weight) (a.H*(12*1+16)+39) a.T s f t ∧
      (∀ i : Fin a.H,NLAPolynomialDegree.readComplex f.memory a.T i.val=(storedTerm a.N (recordBase a.N a.B i.val) s.memory).t) := by
  obtain ⟨t,f,ex,hf,ct,words,mem,ix,re⟩:=weight_execute s pc (a.panel_sep ps .weight)
  obtain ⟨pn,ph,pb,pt,pk,pl,pv,pr⟩:=ps
  have ptr : addr .weight s=a.T:=pt
  rw [ptr] at mem
  rw [ptr,ph,pb,pn] at words
  refine ⟨t,f,⟨ex,hf,?_,fun i hi=>mem i (Or.inl hi),fun i hi clean=>ix i (by omega) clean,re⟩,words⟩
  simpa only [sz,pn,ph] using ct

theorem Arena.lefts (a : Arena) (s : MachineState) (pc : s.pc=0) (ps : a.Ports s) :
    ∃ t f,PackStep (panelCode .left) (a.H*(12*a.N+16)+39) a.L s f t ∧
      (∀ i : Fin a.H,∀ j : Fin a.N,NLAPolynomialDegree.readComplex f.memory a.L (i.val*a.N+j.val)=(storedTerm a.N (recordBase a.N a.B i.val) s.memory).b j) := by
  obtain ⟨t,f,ex,hf,ct,words,mem,ix,re⟩:=left_execute s pc (a.panel_sep ps .left)
  obtain ⟨pn,ph,pb,pt,pk,pl,pv,pr⟩:=ps
  have ptr : addr .left s=a.L:=pl
  rw [ptr] at mem
  rw [ptr,ph,pb,pn] at words
  refine ⟨t,f,⟨ex,hf,?_,fun i hi=>mem i (Or.inl hi),fun i hi clean=>ix i (by omega) clean,re⟩,words⟩
  simpa only [sz,pn,ph] using ct

theorem Arena.rights (a : Arena) (s : MachineState) (pc : s.pc=0) (ps : a.Ports s) :
    ∃ t f,PackStep (panelCode .right) (a.H*(12*a.N+16)+39) a.V s f t ∧
      (∀ i : Fin a.H,∀ j : Fin a.N,NLAPolynomialDegree.readComplex f.memory a.V (i.val*a.N+j.val)=(storedTerm a.N (recordBase a.N a.B i.val) s.memory).a j) := by
  obtain ⟨t,f,ex,hf,ct,words,mem,ix,re⟩:=right_execute s pc (a.panel_sep ps .right)
  obtain ⟨pn,ph,pb,pt,pk,pl,pv,pr⟩:=ps
  have ptr : addr .right s=a.V:=pv
  rw [ptr] at mem
  rw [ptr,ph,pb,pn] at words
  refine ⟨t,f,⟨ex,hf,?_,fun i hi=>mem i (Or.inl hi),fun i hi clean=>ix i (by omega) clean,re⟩,words⟩
  simpa only [sz,pn,ph] using ct

theorem Arena.diag (a : Arena) (s : MachineState) (pc : s.pc=0) (ps : a.Ports s) :
    ∃ t f,PackStep diagCode (1000*(a.H+1)^2+5) a.K s f t ∧
      smallMatrix a.H a.K f.memory=Matrix.diagonal (fun i : Fin a.H=>NLAPolynomialDegree.readComplex s.memory a.T i.val) := by
  obtain ⟨pn,ph,pb,pt,pk,pl,pv,pr⟩:=ps
  obtain ⟨t,f,ex,hf,ct,words,mem,ix,re⟩:=diag_execute s pc (by rw [pt,ph,pk];exact a.scalarEnd)
  rw [ph,pt,pk] at words
  rw [pk] at mem
  refine ⟨t,f,⟨ex,hf,by rwa [ph] at ct,fun i hi=>mem i (Or.inl hi),
    fun i hi cl=>ix i (by omega) (by omega),fun i hi=>re i (by omega)⟩,words⟩

theorem Arena.transposed (a : Arena) (s : MachineState) (pc : s.pc=0) (ps : a.Ports s) :
    ∃ t f,PackStep transposeCode (6+NLAOrdinaryRectangularTransposeProgram.transposeClock a.H a.N) a.R s f t ∧
      (∀ i : Fin a.N,∀ j : Fin a.H,NLAPolynomialDegree.readComplex f.memory a.R (i.val*a.H+j.val)=
        NLAPolynomialDegree.readComplex s.memory a.V (j.val*a.N+i.val)) := by
  obtain ⟨pn,ph,pb,pt,pk,pl,pv,pr⟩:=ps
  obtain ⟨t,f,ex,words⟩:=transpose_execute s pc (by rw [pv,pn,ph,pr];exact a.rightEnd)
  rw [ph,pn,pv,pr] at words
  refine ⟨t,f,⟨ex.execution,ex.halted,by simpa only [ph,pn] using ex.clock,
    fun i hi=>ex.memory i (by rwa [pr]),fun i hi _=>ex.indices i hi,ex.reals⟩,words⟩

end NLARootBatch.Log.Pack
end
