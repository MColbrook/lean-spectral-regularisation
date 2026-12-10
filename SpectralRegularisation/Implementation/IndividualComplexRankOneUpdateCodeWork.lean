module

public import SpectralRegularisation.Implementation.RootOldPoleOuterAllocatedWork
public import SpectralRegularisation.Implementation.ComplexConstantFillWork
public import SpectralRegularisation.Implementation.IndividualComplexBinaryReuseWork
public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsWordFramesWork

@[expose] public section

/-! One literal caller for B+t*u*vrow. All old kernels are attributed:
ordinary allocated outer product, repeated complex fill, and the checked
complex product/difference allocation. No kernel proof is duplicated. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualComplexRankOneUpdateCode
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler

def savedIndices : List ℕ :=
  NLAIndividualAllocatedDirectionsProgram.protectedIndices++[91094,91095]++
    (List.range 100).map (106200+·)++(List.range 100).map (112200+·)

def saveAssignments : List Assignment :=
  savedIndices.zipIdx.map (fun entry=>.add (111500+entry.2) entry.1 111900)

def layoutAssignments (q R : ℕ) : List Assignment := [
  .add 111000 0 111900,.add 111005 31 111900,
  .mul 111006 111000 111000,.add 111007 111006 111006,
  .literal 111020 (NLARootOldPoleOuterLayout.paddingCost q R),
  .add 111021 111007 111007,.add 111022 111000 111000,
  .add 111023 111005 111021,.add 111024 111023 111022,
  .add 111011 111024 111020,.add 111010 111005 111900,
  .add 111012 111011 111007,.add 111013 111012 111007,
  .add 111016 111013 111007,.add 111040 111004 111901]

def headerAssignments (q R : ℕ) : List Assignment :=
  [.literal 111900 0,.literal 111901 1]++saveAssignments++layoutAssignments q R

def outerSetup : List Assignment :=
  [.add 91094 111002 111900,.add 91095 111003 111900]

def fillSetup : List Assignment :=
  [.add 0 111006 111900,.add 16 111011 111900]

def productSetup : List Assignment :=
  [.add 0 111006 111900,.add 15 111010 111900,
    .add 16 111011 111900,.add 17 111012 111900]

def differenceSetup : List Assignment :=
  [.add 0 111006 111900,.add 15 111001 111900,
    .add 16 111012 111900,.add 17 111013 111900]

def scalarProgram : Program := [
  .literal 2 (-1) 1,.read 8 111004 2,.read 9 111040 3,
  .mul 8 8 2 4,.mul 9 9 2 5,.halt]

def scalarState (s : MachineState) : MachineState :=
  {s with pc:=5,registers:=Function.update (Function.update (Function.update s.registers
    2 (-1)) 8 (-s.memory (s.indices 111004))) 9 (-s.memory (s.indices 111040))}

def finishAssignments : List Assignment :=
  savedIndices.zipIdx.map (fun entry=>.add entry.1 (111500+entry.2) 111900)++
    [.add 31 111016 111900]

def sources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : List Program := [
  program (headerAssignments q R),program outerSetup,
  NLARootOldPoleOuterAllocated.outerProgram scheme,program fillSetup,
  scalarProgram,NLAComplexConstantFill.fillProgram,program productSetup,
  NLAIndividualComplexBinaryReuse.binaryProgram .product,program differenceSetup,
  NLAIndividualComplexBinaryReuse.binaryProgram .difference,program finishAssignments]

def size {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : ℕ :=
  ((sources scheme).map List.length).sum

def updateProgram {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  chainCode (sources scheme) 0 (size scheme)++[.halt]

def endPointer (q R n frontier : ℕ) : ℕ :=
  frontier+10*(n*n)+2*n+NLARootOldPoleOuterLayout.paddingCost q R

def coefficient (q R : ℕ) : ℕ :=
  NLARootOldPoleOuterProduct.coefficient q R+NLARootOldPoleOuterLayout.paddingCost q R+2000

theorem assignment_lengths (q R : ℕ) : savedIndices.length=224 ∧
    (headerAssignments q R).length=241 ∧ outerSetup.length=2 ∧ fillSetup.length=2 ∧
    productSetup.length=4 ∧ differenceSetup.length=4 ∧ finishAssignments.length=225 := by
  simp only [savedIndices,NLAIndividualAllocatedDirectionsProgram.protectedIndices,
    List.length_append,List.length_map,List.length_range,List.length_cons,List.length_nil,
    headerAssignments,saveAssignments,List.length_zipIdx,layoutAssignments,
    outerSetup,fillSetup,productSetup,differenceSetup,finishAssignments]
  decide +kernel


theorem scalar_correct (s : MachineState) (hp : s.pc=0) :
    execute scalarProgram 5 s=some (scalarState s) ∧ Halted scalarProgram (scalarState s) := by
  simp [execute,step,scalarProgram,scalarState,hp,Halted]
  funext r
  by_cases h8 : r=8
  · subst r;simp
  by_cases h9 : r=9
  · subst r;simp
  simp [h8,h9]

theorem scalar_frame (s : MachineState) :
    (scalarState s).indices=s.indices ∧ (scalarState s).memory=s.memory ∧
      ∀ r,10 ≤ r → (scalarState s).registers r=s.registers r := by
  refine ⟨rfl,rfl,?_⟩
  intro r hr
  simp only [scalarState,Function.update_of_ne (by omega : r≠9),
    Function.update_of_ne (by omega : r≠8),Function.update_of_ne (by omega : r≠2)]

theorem scalar_value (s : MachineState) (hNext : s.indices 111040=s.indices 111004+1) :
    (⟨(scalarState s).registers 8,(scalarState s).registers 9⟩:ℂ)=
      -NLAPolynomialDegree.readComplex s.memory (s.indices 111004) 0 := by
  apply Complex.ext <;> simp [scalarState,NLAPolynomialDegree.readComplex,hNext]

theorem compiled_length {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) :
    (chainCode (sources scheme) 0 (size scheme)).length=size scheme :=
  chainCode_length (sources scheme) 0 (size scheme)

theorem program_halted {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (s : MachineState) (hp : s.pc=size scheme) : Halted (updateProgram scheme) s := by
  change (chainCode (sources scheme) 0 (size scheme)++[.halt])[s.pc]?=some .halt
  rw [hp]
  simpa only [List.append_nil,compiled_length] using
    instruction_at_prefix (chainCode (sources scheme) 0 (size scheme)) [] .halt

theorem chain_executes {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    {initial final : MachineState} {ticks : ℕ}
    (h : ChainExecution (sources scheme) initial ticks final) (hp : initial.pc=0) :
    execute (updateProgram scheme) ticks initial=some {final with pc:=size scheme} :=
  NLARootChargedChainEndpoint.chain_executes (sources scheme) (size scheme)
    (by change (program (headerAssignments q R)::_)≠[];exact List.cons_ne_nil _ _)
    initial final ticks hp h

theorem allocation_bound (q R n frontier : ℕ) :
    endPointer q R n frontier ≤ frontier+coefficient q R*(n+1)^2 := by
  unfold endPointer coefficient
  nlinarith only [Nat.zero_le (NLARootOldPoleOuterProduct.coefficient q R),
    Nat.zero_le (NLARootOldPoleOuterLayout.paddingCost q R),Nat.zero_le n,
    Nat.zero_le (n*n),Nat.zero_le (NLARootOldPoleOuterLayout.paddingCost q R*n),
    Nat.zero_le (NLARootOldPoleOuterLayout.paddingCost q R*(n*n)),
    Nat.zero_le (NLARootOldPoleOuterProduct.coefficient q R*n),
    Nat.zero_le (NLARootOldPoleOuterProduct.coefficient q R*(n*n))]

theorem quadratic_clock (q R n outer : ℕ)
    (hOuter : outer ≤ (NLARootOldPoleOuterProduct.coefficient q R+21)*(n+1)^2) :
    outer+494+(6*(n*n)+4)+(26*(n*n)+23)+(18*(n*n)+21) ≤ coefficient q R*(n+1)^2 := by
  unfold coefficient
  nlinarith only [hOuter,Nat.zero_le (NLARootOldPoleOuterLayout.paddingCost q R),
    Nat.zero_le n,Nat.zero_le (n*n),
    Nat.zero_le (NLARootOldPoleOuterLayout.paddingCost q R*n),
    Nat.zero_le (NLARootOldPoleOuterLayout.paddingCost q R*(n*n))]

end NLAIndividualComplexRankOneUpdateCode
end
