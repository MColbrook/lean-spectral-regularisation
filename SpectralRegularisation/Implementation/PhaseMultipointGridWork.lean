module

public import SpectralRegularisation.Implementation.PhaseMultipointPreludeWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseMultipointGrid
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAPhaseMultipointProgram NLAPhaseMultipointMetadata NLAPhaseMultipointCode NLAPhaseMultipointPrelude

theorem copy_jump (k next : ℕ) (s : MachineState)
    (hs : (phaseProgram k)[s.pc]?=some (.copy 0 0 (address k next))) :
    execute (phaseProgram k) 1 s=some (callResult k next s) := by
  simp [execute,step,hs,callResult]

def radiusState (k : ℕ) (s : MachineState) : MachineState :=
  {s with pc:=address k 2,registers:=Function.update s.registers 10 (s.registers 40)}

theorem radius_execute (k : ℕ) (s : MachineState) (hp : s.pc=address k 1) :
    execute (phaseProgram k) 1 s=some (radiusState k s) := by
  have hs : (phaseProgram k)[address k 1]?=some (.copy 10 40 (address k 2)) := by
    rw [program_split k 1 (by decide),←beforeBlocks_length k 1 (by decide)]
    simpa only [block,List.singleton_append,List.append_assoc] using
      instruction_at_prefix (beforeBlocks k 1) (afterBlocks k 1) (.copy 10 40 (address k 2))
  simp [execute,step,hp,hs,radiusState]

theorem radius_fields (k N psrc B : ℕ) (s : MachineState) (h : Cache N psrc B s) :
    Cache N psrc B (radiusState k s) ∧ (radiusState k s).memory=s.memory ∧
      (radiusState k s).indices=s.indices ∧ (radiusState k s).registers 10=s.registers 40 ∧
      (∀ r : ℕ, 41 ≤ r → (radiusState k s).registers r=s.registers r) := by
  refine ⟨cache_transfer_slots N psrc B s _ h (by intro i hi;rfl),rfl,rfl,by simp [radiusState],?_⟩
  intro r hr
  simp [radiusState,Function.update_of_ne (by omega : r≠10)]

theorem grid_call (k N psrc B : ℕ) (hN : 0<N) (radius : ℝ)
    (s : MachineState) (hp : s.pc=address k 3) (hCache : Cache N psrc B s)
    (hMesh : s.indices 0=mesh N) (hBase : s.indices 5=B) (hRadius : s.registers 10=radius) :
    ∃ ticks f,execute (phaseProgram k) ticks s=some f ∧ f.pc=address k 4 ∧
      ticks≤88*(mesh N+1)+40 ∧ Cache N psrc B f ∧
      f.memory=NLACayleyGridMachine.writeSamples s.memory B
        (NLACayleyGridMachine.flatSample (mesh N) radius) (sampleCount N) ∧
      (∀ i : ℕ, 38100 ≤ i → f.indices i=s.indices i) ∧
      (∀ r : ℕ, 15 ≤ r → f.registers r=s.registers r) := by
  have hPos : 0<mesh N := by unfold mesh;omega
  obtain ⟨t,u,he,ht,hs,h0,h5,h3,hmem,hi,hr⟩:=
    NLACayleyGridMachine.grid_in_caller (beforeBlocks k 3) (afterBlocks k 3)
      (.copy 0 0 (address k 4)) s (mesh N) B radius hPos
      (by simpa only [beforeBlocks_length k 3 (by decide)] using hp) hMesh hBase hRadius
  rw [←program_at_call k 3 4 NLACayleyGridMachine.gridProgram (by decide) rfl] at he hs
  refine ⟨t+1,callResult k 4 u,?_,rfl,by omega,?_,hmem,?_,hr⟩
  · rw [execute_add,he,Option.bind_some]
    exact copy_jump k 4 u hs
  · have hsmall : ∀ i∈cacheSlots,9 ≤ i := by simp [cacheSlots]
    exact cache_transfer_slots N psrc B s _ hCache (by intro i hslot;exact hi i (hsmall i hslot))
  · intro i hn;exact hi i (by omega)

theorem grid_complex_words (memory : ℕ → ℝ) (N B : ℕ) (radius : ℝ)
    (i : ℕ) (hi : i<sampleCount N) :
    NLAPolynomialDegree.readComplex
      (NLACayleyGridMachine.writeSamples memory B (NLACayleyGridMachine.flatSample (mesh N) radius) (sampleCount N)) B i=
      NLACayleyGridMachine.flatSample (mesh N) radius i := by
  have h:=NLACayleyGridMachine.writeSamples_values memory B
    (NLACayleyGridMachine.flatSample (mesh N) radius) (sampleCount N) i hi
  apply Complex.ext
  · simpa [NLAPolynomialDegree.readComplex] using h.1
  · simpa [NLAPolynomialDegree.readComplex] using h.2

end NLAPhaseMultipointGrid
