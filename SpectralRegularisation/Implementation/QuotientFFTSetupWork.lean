module

public import SpectralRegularisation.Implementation.QuotientFFTInvariantWork
public import SpectralRegularisation.Implementation.QuotientFFTActualProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientFFTSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootFFTIndexPrimitives
open NLAQuotientFFTProgram NLAQuotientFFTCalls NLAQuotientFFTCached
open NLAQuotientFFTInvariant NLAQuotientFFTActualProgram

theorem setup_execution_actual (ell D step source arena : ℕ) (s : MachineState) (hp : s.pc=0)
    (he : s.indices 63000=ell) (hD : s.indices 63001=D) (hs : s.indices 63002=step)
    (hsrc : s.indices 63003=source) (ha : s.indices 63004=arena) :
    ∃f,execute code (3*ell+27) s=some f ∧ f.pc=address halvingProgram powerProgram 3 ∧
      RunInvariant ell D step source arena s 0 source arena (arena+bufferSpan ell D) f := by
  let ready:=prepared halvingProgram powerProgram 0 1 setupAssignments s
  have eReady : execute code 14 s=some ready :=
    setup_execution halvingProgram powerProgram 0 1 setupAssignments (by decide) rfl s
      (by simpa [address] using hp)
  have hReady : Initialized ell D step source arena ready := by
    apply initialized_transfer ell D step source arena (run setupAssignments s) ready
      (setup_initialized ell D step source arena s he hD hs hsrc ha)
    intro i hi
    exact congrFun (prepared_indices halvingProgram powerProgram 0 1 setupAssignments s) i
  obtain ⟨powered,ePower,pPower,hPower,_counter,mPower,rPower,nPower⟩:=power_call ready rfl
  have hPowered : Initialized ell D step source arena powered :=
    initialized_transfer ell D step source arena ready powered hReady nPower
  have hL : powered.indices 62301=2^ell := by
    simpa only [hReady.power_input] using hPower
  let final:=prepared halvingProgram powerProgram 2 3 allocationAssignments powered
  have eFinal : execute code 7 powered=some final :=
    setup_execution halvingProgram powerProgram 2 3 allocationAssignments (by decide) rfl powered pPower
  have hCached : Cached ell D step source arena (2^ell) 0 1 (2^ell)
      source arena (arena+bufferSpan ell D) final := by
    apply cached_transfer ell D step source arena (2^ell) 0 1 (2^ell)
      source arena (arena+bufferSpan ell D) (run allocationAssignments powered) final
      (allocation_cached ell D step source arena (2^ell) powered hPowered hL)
    intro i hi
    exact congrFun (prepared_indices halvingProgram powerProgram 2 3 allocationAssignments powered) i
  have hMemory : final.memory=s.memory :=
    (prepared_memory halvingProgram powerProgram 2 3 allocationAssignments powered).trans
      (mPower.trans (prepared_memory halvingProgram powerProgram 0 1 setupAssignments s))
  have hReals : final.registers=s.registers :=
    (prepared_reals halvingProgram powerProgram 2 3 allocationAssignments powered).trans
      (rPower.trans (prepared_reals halvingProgram powerProgram 0 1 setupAssignments s))
  have hHigh (i : ℕ) (hi : 64000 ≤ i) : final.indices i=s.indices i := by
    rw [prepared_indices]
    calc
      _=powered.indices i:=assignments_high allocationAssignments (Or.inr (Or.inl rfl)) powered i hi
      _=ready.indices i:=nPower i (Or.inr (by omega))
      _=(run setupAssignments s).indices i:=congrFun
        (prepared_indices halvingProgram powerProgram 0 1 setupAssignments s) i
      _=s.indices i:=assignments_high setupAssignments (Or.inl rfl) s i hi
  refine ⟨final,?_,rfl,hCached,by omega,Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩,?_,?_,hHigh,?_⟩
  · have hClock : 3*ell+27=14+(3*ready.indices 62300+6)+7:=by rw [hReady.power_input];omega
    rw [hClock,execute_add,execute_add,eReady,Option.bind_some,ePower,Option.bind_some,eFinal]
  · rw [hMemory]
    exact NLAQuotientFFTStockham.initial_invariant (2^ell)
      ((NLAQuotientFFTPrincipalRoot.quotientRoot ℂ D)^step) _
  · intro x hx
    exact congrFun hMemory x
  · intro i hi
    exact congrFun hReals i

end NLAQuotientFFTSetup
