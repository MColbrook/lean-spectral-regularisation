module


public import SpectralRegularisation.Implementation.RootAssemblyBasisMatrixFrameWork
public import SpectralRegularisation.Implementation.RootAssemblyBasisArenaSlotsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyBasisFile
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLAMatrixMemoryRefinement NLARootAssemblyBasisWrite

abbrev Cell := Fin 32
abbrev File (n:ℕ) := Cell → CMatrix n
def key (i:Cell):=150200+i.val
def contents (n base:ℕ) (s:MachineState) : File n := fun i=>readMatrix s.memory (slot base n i.val) n

structure Layout (n base:ℕ) (s:MachineState):Prop where
  dimension:s.indices 150082=n
  pointers:∀ i:Cell,s.indices (key i)=slot base n i.val

def External (n base z:ℕ):Prop:=z<base ∨ slot base n 32≤z

/-- A single write to one separated square changes that matrix alone and
preserves the original memory before and after the allocated file. -/
theorem one_write {n base:ℕ} (s f:MachineState) (dst:Cell) (M:CMatrix n)
    (value:readMatrix f.memory (slot base n dst.val) n=M)
    (frame:∀ z,z<slot base n dst.val ∨ slot base n dst.val+2*(n*n)≤z → f.memory z=s.memory z) :
    contents n base f=Function.update (contents n base s) dst M ∧
    ∀ z,External n base z → f.memory z=s.memory z:=by
  constructor
  · funext i
    by_cases same:i=dst
    · subst i
      simpa only [contents,Function.update_self] using value
    · rw [Function.update_of_ne same]
      ext r c
      change readMatrix f.memory (slot base n i.val) n r c=readMatrix s.memory (slot base n i.val) n r c
      rw [NLARootSeedDualRowsMeaning.readMatrix_entry,NLARootSeedDualRowsMeaning.readMatrix_entry]
      have different:i.val≠dst.val:=fun h=>same (Fin.ext h)
      have bound:=NLAMatrixMemoryRefinement.rowMajor_lt n r.val c.val r.isLt c.isLt
      rw [Nat.mul_comm n r.val] at bound
      apply Complex.ext
      · exact frame _ (slot_frame base n i.val dst.val different _ (by omega))
      · have kept:=frame _ (slot_frame base n i.val dst.val different (2*(r.val*n+c.val)+1) (by omega))
        simpa only [NLAPolynomialDegree.readComplex,Nat.add_assoc] using kept
  · intro z hz
    refine frame _ ?_
    have after:=slot_room base n dst.val 32 dst.isLt
    have begin:base≤slot base n dst.val:=by simp [slot]
    rcases hz with before|later <;> omega

/-- A charged ordinary program implements an operation on the separate
matrices. High integer registers, scalar state and external real words are
available to each following parent-assembly operation. -/
def Runs (n base:ℕ) (P:Program) (cost:ℕ) (action:File n→File n):Prop:=
  ∀ s:MachineState,Layout n base s → ∃ t f,execute P t {s with pc:=0}=some f ∧ Halted P f ∧ t≤cost ∧
    contents n base f=action (contents n base s) ∧ (∀ z,External n base z → f.memory z=s.memory z) ∧
    (∀ i,60600≤ i → f.indices i=s.indices i) ∧ (∀ i,210≤ i → f.registers i=s.registers i)

theorem compose {n base u v:ℕ} {P Q:Program} {A B:File n→File n}
    (first:Runs n base P u A) (second:Runs n base Q v B):
    Runs n base (sequenceProgram P Q) (u+1+v) (B ∘ A):=by
  intro s setup
  obtain ⟨t,m,ep,hp,ct,one,frame,idx,reg⟩:=first s setup
  have cfg:Layout n base m:=⟨(idx _ (by decide)).trans setup.dimension,
    fun i=>(idx (key i) (by dsimp [key];omega)).trans (setup.pointers i)⟩
  obtain ⟨w,f,eq,hq,cw,two,safe,ix,real⟩:=second m cfg
  exact ⟨_,_,execute_sequence P Q {s with pc:=0} m f _ _ ep hp eq,halted_sequence _ _ _ hq,by omega,
    two.trans (congrArg B one),fun z hz=>(safe z hz).trans (frame z hz),
    fun i hi=>(ix i hi).trans (idx i hi),fun i hi=>(real i hi).trans (reg i hi)⟩

end NLARootAssemblyBasisFile
end
