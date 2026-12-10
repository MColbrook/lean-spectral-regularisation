module

public import SpectralRegularisation.Implementation.PhaseMultipointAnalyticWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseMultipointPrefix
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAPhaseMultipointProgram NLAPhaseMultipointMetadata NLAPhaseMultipointCode
open NLAPhaseMultipointPrelude NLAPhaseMultipointGrid

theorem grid_prefix (k N psrc B : ℕ) (hN : 0<N) (radius : ℝ)
    (s : MachineState) (hp : s.pc=0) (hCount : s.indices 0=N)
    (hP : s.indices 15=psrc) (hB : s.indices 17=B) (hRadius : s.registers 40=radius) :
    ∃ ticks f,execute (phaseProgram k) ticks s=some f ∧ f.pc=address k 4 ∧
      ticks≤88*(mesh N+1)+58 ∧ Cache N psrc B f ∧
      f.memory=NLACayleyGridMachine.writeSamples s.memory B
        (NLACayleyGridMachine.flatSample (mesh N) radius) (sampleCount N) ∧
      (∀ i : ℕ, 38100 ≤ i → f.indices i=s.indices i) ∧
      (∀ r : ℕ, 41 ≤ r → f.registers r=s.registers r) := by
  obtain ⟨u,he0,hpu,hcu,hmu,hru,hiu⟩:=setup_execute k N psrc B s hp hCount hP hB
  let r:=radiusState k u
  have he1 : execute (phaseProgram k) 1 u=some r := radius_execute k u hpu
  obtain ⟨hcr,hmr,hir,hr10,hrr⟩:=radius_fields k N psrc B u hcu
  have hKeep : ∀ a∈gridAssignments,destination a∉cacheSlots := by simp [gridAssignments,destination,cacheSlots]
  have hWrites : ∀ a∈gridAssignments,destination a<38100 := by simp [gridAssignments,destination]
  obtain ⟨v,he2,hpv,hcv,hmv,hrv,hiv,hivHigh⟩:=assignments_execute k N psrc B 2 3 gridAssignments
    (by decide) rfl hKeep hWrites r rfl hcr
  have he2' : execute (phaseProgram k) 3 r=some v := by simpa only [gridAssignments_length] using he2
  have hcr0 : Cache N psrc B {r with pc:=0} := cache_transfer_slots N psrc B r _ hcr (by intro i hi;rfl)
  have hv0 : v.indices 0=mesh N := by rw [hiv];exact (grid_ready N psrc B _ hcr0).1
  have hv5 : v.indices 5=B := by rw [hiv];exact (grid_ready N psrc B _ hcr0).2
  have hvRadius : v.registers 10=radius := by
    rw [hrv]
    exact hr10.trans ((congrFun hru 40).trans hRadius)
  obtain ⟨t,f,he3,hpf,ht,hcf,hmf,hif,hrf⟩:=grid_call k N psrc B hN radius v hpv hcv hv0 hv5 hvRadius
  refine ⟨18+t,f,?_,hpf,by omega,hcf,?_,?_,?_⟩
  · change execute (phaseProgram k) ((14+1+3)+t) s=some f
    rw [execute_add,execute_add,execute_add,he0,Option.bind_some,he1,Option.bind_some,he2',Option.bind_some]
    exact he3
  · rw [hmf,hmv,hmr,hmu]
  · intro i hi
    exact (hif i hi).trans ((hivHigh i hi).trans ((congrFun hir i).trans (hiu i hi)))
  · intro x hx
    exact (hrf x (by omega)).trans ((congrFun hrv x).trans ((hrr x hx).trans (congrFun hru x)))

theorem read_complex_prefix (initial memory : ℕ → ℝ) (N psrc B : ℕ)
    (hBefore : psrc+2*N≤B) (hFrame : ∀ z : ℕ,z<B → memory z=initial z)
    (i : ℕ) (hi : i<N) :
    NLAPolynomialDegree.readComplex memory psrc i=NLAPolynomialDegree.readComplex initial psrc i := by
  apply Complex.ext
  · change memory (psrc+2*i)=initial (psrc+2*i)
    exact hFrame _ (by omega)
  · change memory (psrc+2*i+1)=initial (psrc+2*i+1)
    exact hFrame _ (by omega)

end NLAPhaseMultipointPrefix
