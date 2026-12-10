module


public import SpectralRegularisation.Implementation.RootAssemblyStoredChildWork
public import SpectralRegularisation.Implementation.VectorRawScaleWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyChildPacket
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
  NLAMatrixMemoryRefinement NLAPolynomialDegree

def headerArgs : List Assignment := [
  .literal 150089 1,.add 150090 150087 150089,.add 15 150090 150089,
  .mul 16 150083 150083,.add 150091 16 16,.add 31 15 150091]

def headerCore : Program := [
  .indexToReal 10 150083 1,.write 150087 10 2,.literal 11 64 3,
  .div 12 90000 11 4,.write 150090 12 5,.literal 8 2 6,.literal 9 0 7,.halt]

def prepared (s : MachineState) : MachineState :=
  {s with
    pc:=7
    registers:=Function.update (Function.update (Function.update (Function.update (Function.update
     s.registers 10 (s.indices 150083:ℝ)) 11 64) 12 (s.registers 90000/64)) 8 2) 9 0
    memory:=Function.update (Function.update s.memory (s.indices 150087) (s.indices 150083:ℝ))
     (s.indices 150090) (s.registers 90000/64)}

theorem header_exec (s : MachineState) :
    execute headerCore 7 {s with pc:=0}=some (prepared s) ∧ Halted headerCore (prepared s) := by
  constructor
  · norm_num [execute,step,headerCore,prepared,Function.update]
  · rfl

def prepProgram : Program := sequenceProgram (program headerArgs) headerCore
def finishProgram : Program := sequenceProgram prepProgram NLAComplexPolynomialScale.scaleProgram

structure Result (d base : ℕ) (s o : MachineState) : Prop where
  dimension : o.memory base=(d:ℝ)
  tolerance : o.memory (base+1)=s.registers 90000/64
  matrix : readMatrix o.memory (base+2) d=(1/2:ℂ) • readMatrix s.memory (base+2) d
  frontier : o.indices 31=base+2+2*(d*d)
  pointer : o.indices 150087=base
  parent_memory : ∀ a,a<base ∨ base+2+2*(d*d)≤a → o.memory a=s.memory a

theorem finish (d base : ℕ) (s : MachineState) (dim : s.indices 150083=d) (ptr : s.indices 150087=base) :
    ∃ t o,execute finishProgram t {s with pc:=0}=some o ∧ Halted finishProgram o ∧
      t=18*(d*d)+22 ∧ Result d base s o := by
  let g:=run headerArgs {s with pc:=0}
  let u:=prepared g
  have va : g.indices 150083=d ∧ g.indices 150087=base ∧ g.indices 150090=base+1 ∧
      g.indices 15=base+2 ∧ g.indices 16=d*d ∧ g.indices 31=base+2+2*(d*d) := by
    simp [g,headerArgs,run,applyAssignment,destination,value,ptr,dim,two_mul,Nat.add_assoc]
  obtain ⟨gd,gp,gq,g15,g16,g31⟩:=va
  have gm : g.memory=s.memory := run_memory headerArgs {s with pc:=0}
  have gr : g.registers=s.registers := run_reals headerArgs {s with pc:=0}
  have ha:=program_correct headerArgs {s with pc:=0} rfl
  have hc:=header_exec g
  have ep:=execute_sequence (program headerArgs) headerCore {s with pc:=0} g u _ _ ha.1 ha.2.1 hc.1
  have hp:=halted_sequence (program headerArgs) headerCore u hc.2
  have scalar : leadingValue u=2 := by apply Complex.ext <;> norm_num [leadingValue,u,prepared,Function.update]
  obtain ⟨o,ex,halt,_,hr⟩:=NLAVectorRawScale.scaleProgram_correct (d*d) (base+2) 2 {relocateState (program headerArgs).length u with pc:=0}
    rfl g15 g16 scalar (Or.inr (by norm_num))
  have e:=execute_sequence prepProgram NLAComplexPolynomialScale.scaleProgram {s with pc:=0} _ o _ _ ep hp ex
  have frame (a : ℕ) (hx : a≠base ∧ a≠base+1) : u.memory a=s.memory a := by
    simp [u,prepared,gp,gq,gm,Function.update,hx.1,hx.2]
  refine ⟨_,_,e,halted_sequence _ _ _ halt,?_,?_,?_,?_,(hr.indices 31 (by decide)).trans g31,
    (hr.indices 150087 (by decide)).trans gp,?_⟩
  · change 6+1+7+1+(18*(d*d)+7)=_;omega
  · refine (hr.memory base (Or.inl (by omega))).trans ?_
    change u.memory base=_
    simp [u,prepared,gp,gq,gd,Function.update]
  · refine (hr.memory (base+1) (Or.inl (by omega))).trans ?_
    change u.memory (base+1)=_
    simp [u,prepared,gp,gq,gr,Function.update]
  · ext i j : 1
    rw [NLARootSeedDualRowsMeaning.readMatrix_entry]
    change _=(1/2:ℂ)*readMatrix s.memory (base+2) d i j
    rw [NLARootSeedDualRowsMeaning.readMatrix_entry]
    have row : i.val*d+j.val<d*d := by
      simpa only [Nat.mul_comm d i.val] using rowMajor_lt d i.val j.val i.isLt j.isLt
    have word:=hr.words (i.val*d+j.val) row
    have unchanged : NLAPolynomialDegree.readComplex u.memory (base+2) (i.val*d+j.val)=NLAPolynomialDegree.readComplex s.memory (base+2) (i.val*d+j.val) := by
      apply Complex.ext
      · apply frame;omega
      · apply frame;omega
    change NLAPolynomialDegree.readComplex o.memory _ _=NLAPolynomialDegree.readComplex u.memory _ _ / 2 at word
    dsimp only [relocateState]
    rw [word,unchanged];ring
  · intro a hx
    apply Eq.trans (hr.memory a ?_) (frame a (by omega))
    omega

end NLARootAssemblyChildPacket
end
