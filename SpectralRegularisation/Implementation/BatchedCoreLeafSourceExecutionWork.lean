module

public import SpectralRegularisation.Implementation.BatchedCoreLeafCallerWork
public import SpectralRegularisation.Implementation.BatchedCoreLeafSourceAlgebraWork

@[expose] public section

noncomputable section
namespace NLABatchedCoreLeafSourceExecution
open DeterministicSpectralRegularisation
open NLABatchedCoreTwoProductProgram NLABatchedCoreTwoProductData
open NLABatchedCoreTwoProductBuffers NLABatchedCoreTwoProductArguments
open NLABatchedCoreTwoProductExecution NLABatchedCoreLeafExecution NLABatchedCoreLeafSourceAlgebra
variable {q R : ℕ}

theorem leafProgram_source_correct (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (hK : 2 ≤ K) (hq : 2 ≤ q) (L : Layout) (hMode : L.mode≠0)
    (s : MachineState) (hpc : s.pc=0) (hi : Inputs L s) (v : Valid L)
    (hOutArena : L.output+2*(L.beta*L.outputCount) ≤ L.arena) :
    ∃ ticks t,execute (twoProductProgram K scheme) ticks s=some t ∧ Halted (twoProductProgram K scheme) t ∧
      t.pc=address K scheme 20 ∧ Ready L t ∧ ticks ≤ executionClock K q R L ∧ t.indices 17=bufferEnd L ∧
      (∀ col : Fin L.beta,∀ k<L.outputCount,
        NLABatchedPolynomialJoinGeometry.outputValue (joinLayout L) t.memory col.val k=
          NLABatchedPolynomialJoinGeometry.outputValue (joinLayout L) s.memory col.val k+
            (sourceLeaf L s.memory col).coeff k) ∧
      (∀ z,z<L.buffer → t.memory z=s.memory z) ∧
      NLABatchedCoreTwoProductFrame.MemoryFrame K q R L s.memory t.memory ∧
      (∀ i,18200 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨ticks,t,he,hh,hp,hr,ht,ho,hu,hm,hf,hi',hx⟩:=
    leafProgram_correct K scheme hK hq L hMode s hpc hi v hOutArena
  refine ⟨ticks,t,he,hh,hp,hr,ht,ho,?_,hm,hf,hi',hx⟩
  intro col k hk
  have h:=hu col.val col.isLt k hk
  rwa [canonicalLeaf_eq_sourceLeaf L s.memory hMode col] at h

theorem leafProgram_source_in_caller (before after : Program) (stop : Instruction)
    (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (hK : 2 ≤ K) (hq : 2 ≤ q)
    (L : Layout) (hMode : L.mode≠0) (s : MachineState) (hpc : s.pc=before.length)
    (hi : Inputs L s) (v : Valid L)
    (hOutArena : L.output+2*(L.beta*L.outputCount) ≤ L.arena) :
    ∃ ticks t,execute (embedProgram before (twoProductProgram K scheme) after stop) ticks s=some t ∧
      (embedProgram before (twoProductProgram K scheme) after stop)[t.pc]?=some stop ∧
      t.pc=before.length+address K scheme 20 ∧ Ready L t ∧ ticks ≤ executionClock K q R L ∧
      t.indices 17=bufferEnd L ∧
      (∀ col : Fin L.beta,∀ k<L.outputCount,
        NLABatchedPolynomialJoinGeometry.outputValue (joinLayout L) t.memory col.val k=
          NLABatchedPolynomialJoinGeometry.outputValue (joinLayout L) s.memory col.val k+
            (sourceLeaf L s.memory col).coeff k) ∧
      (∀ z,z<L.buffer → t.memory z=s.memory z) ∧
      NLABatchedCoreTwoProductFrame.MemoryFrame K q R L s.memory t.memory ∧
      (∀ i,18200 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨ticks,t,he,hh,hp,hr,ht,ho,hu,hm,hf,hi',hx⟩:=
    NLABatchedCoreLeafCaller.leafProgram_in_caller before after stop K scheme hK hq L hMode s hpc hi v hOutArena
  refine ⟨ticks,t,he,hh,hp,hr,ht,ho,?_,hm,hf,hi',hx⟩
  intro col k hk
  have h:=hu col.val col.isLt k hk
  rwa [canonicalLeaf_eq_sourceLeaf L s.memory hMode col] at h

end NLABatchedCoreLeafSourceExecution
