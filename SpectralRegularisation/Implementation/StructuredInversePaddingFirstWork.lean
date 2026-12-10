module

public import SpectralRegularisation.Implementation.StructuredInversePaddingSetupWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredInversePaddingFirst
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAStructuredInversePaddingProgram NLAStructuredInversePaddingSetup NLAStructuredInverseDFSLayout
  NLAStructuredInverseRawInput NLARectangularCropRoot NLAIdentityPaddingRefinement

def firstEnd (N w base : ℕ) : ℕ := base+4*N*N+inputV N w base

/-- The first five real subroutines construct the identity-padded matrix and
row-padded left generator from the original ordinary arrays. -/
theorem first_trace (n N w a u v nodes base : ℕ) (hN : n ≤ N) (s : MachineState)
    (h : Inputs n N w a u v nodes base s)
    (hASeparate : a+2*n*n ≤ base) (hUSeparate : u+2*n*w ≤ base) :
    ∃ ticks final, ChainExecution (sources.take 5) s ticks final ∧
      ticks ≤ 100*(N*N+1)+(12*N*w+22)+24 ∧
      Caches n N w a u v nodes base final ∧
      readRect final.memory base N N=paddedIdentity n N hN (readRect s.memory a n n) ∧
      readRect final.memory (inputU N w base) N w=
        NLAStructuredInversePaddingDisplacement.paddedU n N w hN (readRect s.memory u n w) ∧
      (∀ x, x<base ∨ firstEnd N w base ≤ x → final.memory x=s.memory x) ∧
      (∀ i, 6800 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i=s.registers i) := by
  let setup := run setupArguments {s with pc:=0}
  obtain ⟨heSetup,hhSetup,hpSetup⟩ := program_correct setupArguments {s with pc:=0} rfl
  have hSetup := setup_values n N w a u v nodes base s h
  let aReady := run aArguments {setup with pc:=0}
  obtain ⟨heAArgs,hhAArgs,hpAArgs⟩ := program_correct aArguments {setup with pc:=0} rfl
  obtain ⟨⟨hn,hOrder,hSource,hBase⟩,hACaches⟩ := a_values n N w a u v nodes base setup hSetup
  obtain ⟨tA,padded,heA,hhA,hpA,htA,hvA,hmA,hiA,hrA⟩ :=
    NLAIdentityPaddingProgram.paddingProgram_correct n N a base hN {aReady with pc:=0} rfl
      hn hOrder hSource hBase hASeparate
  have hPaddedCaches : Caches n N w a u v nodes base padded :=
    Caches.transfer n N w a u v nodes base hACaches (by intro i hi;exact hiA i (by omega))
  let uReady := run uArguments {padded with pc:=0}
  obtain ⟨heUArgs,hhUArgs,hpUArgs⟩ := program_correct uArguments {padded with pc:=0} rfl
  obtain ⟨hU,hUCaches⟩ := u_values n N w a u v nodes base padded hPaddedCaches
  have hUSeparate' : u+2*n*w ≤ inputU N w base := by
    dsimp [inputU]
    omega
  obtain ⟨tU,final,heU,hhU,hpU,htU,hvU,hmU,hiU,hrU⟩ :=
    NLAStructuredGeneratorRowPadding.rowPadding_correct n N w u (inputU N w base) hN
      {uReady with pc:=0} rfl ⟨hU.old_count,hU.new_count,hU.source_eq,hU.output_eq⟩ hUSeparate'
  have hFinalCaches : Caches n N w a u v nodes base final :=
    Caches.transfer n N w a u v nodes base hUCaches (by intro i hi;exact hiU i (by omega))
  have hUTail := ChainExecution.cons NLAStructuredWordPaddingProgram.padProgram [] uReady final final tU 0 heU hhU (ChainExecution.nil final)
  have hUArgsTail := ChainExecution.cons (program uArguments) _ padded uReady final 4 _ heUArgs hhUArgs hUTail
  have hATail := ChainExecution.cons NLAIdentityPaddingProgram.paddingProgram _ aReady padded final tA _ heA hhA hUArgsTail
  have hAArgsTail := ChainExecution.cons (program aArguments) _ setup aReady final 4 _ heAArgs hhAArgs hATail
  have hAll := ChainExecution.cons (program setupArguments) _ s setup final 11 _ heSetup hhSetup hAArgsTail
  have hmSetup : setup.memory=s.memory := run_memory setupArguments _
  have hmAArgs : aReady.memory=setup.memory := run_memory aArguments _
  have hmUArgs : uReady.memory=padded.memory := run_memory uArguments _
  have hmAPrefix : ∀ x<base, padded.memory x=s.memory x := by
    intro x hx
    exact (hmA x (Or.inl hx)).trans ((congrFun hmAArgs x).trans (congrFun hmSetup x))
  have hvA' : readRect padded.memory base N N=paddedIdentity n N hN (readRect s.memory a n n) := by
    simpa only [←readRect_square,hmAArgs,hmSetup] using hvA
  have hAAfter : readRect final.memory base N N=readRect padded.memory base N N := by
    apply readRect_prefix padded.memory final.memory base N N (inputU N w base)
    · dsimp [inputU];omega
    · intro x hx
      exact (hmU x (Or.inl hx)).trans (congrFun hmUArgs x)
  have hUSource : readRect uReady.memory u n w=readRect s.memory u n w := by
    rw [hmUArgs]
    exact readRect_prefix s.memory padded.memory u n w base hUSeparate hmAPrefix
  change readRect final.memory (inputU N w base) N w=
    NLAStructuredInversePaddingDisplacement.paddedU n N w hN (readRect uReady.memory u n w) at hvU
  rw [hUSource] at hvU
  refine ⟨tA+tU+24,final,?_,by omega,hFinalCaches,hAAfter.trans hvA',hvU,?_,?_,?_⟩
  · convert hAll using 1 <;> first | rfl | omega
  · intro x hx
    have hOutA : x<base ∨ base+4*N*N ≤ x := by dsimp [firstEnd] at hx;omega
    have hOutU : x < inputU N w base ∨ inputU N w base+2*N*w ≤ x := by
      dsimp [firstEnd,inputV,inputU] at hx ⊢
      omega
    exact (hmU x hOutU).trans ((congrFun hmUArgs x).trans
      ((hmA x hOutA).trans ((congrFun hmAArgs x).trans (congrFun hmSetup x))))
  · intro i hi
    calc final.indices i = uReady.indices i := hiU i (by omega)
         _ = padded.indices i := argument_frame uArguments (by decide) padded i (by omega)
         _ = aReady.indices i := hiA i (by omega)
         _ = setup.indices i := argument_frame aArguments (by decide) setup i (by omega)
         _ = s.indices i := setup_high_frame s i hi
  · intro i hi
    calc final.registers i = uReady.registers i := hrU i hi
         _ = padded.registers i := congrFun (run_reals uArguments _) i
         _ = aReady.registers i := hrA i hi
         _ = setup.registers i := congrFun (run_reals aArguments _) i
         _ = s.registers i := congrFun (run_reals setupArguments _) i

end NLAStructuredInversePaddingFirst
