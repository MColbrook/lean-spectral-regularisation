module

public import SpectralRegularisation.Implementation.LocalIterationScalarCauchyJetJetsWork

@[expose] public section

/-! Internal two-stage setup/field-array calls for the fixed rational jet.
The intermediate cache consists solely of metadata already produced by
the two actual jets. Every supplied word equality concerns the current
heap; the successful kernel trace is constructed by this lemma. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationScalarCauchyJetBinaryStages
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
  NLAUniformMatrixScheduler NLALocalIterationScalarCauchyJetProgram
  NLALocalIterationScalarCauchyJetCache NLALocalIterationScalarCauchyJetJets
open NLALocalIterationComplexBinaryKernel (Operation admissible)

structure CoreCache (n m poles left right q B : ℕ) (s : MachineState) : Prop
    extends Cache n m poles left right q B s where
  n_values : s.indices 112020=nValues n m B
  n_derivatives : s.indices 112021=nDerivatives n m B
  q_values : s.indices 112022=qValues n m B
  q_derivatives : s.indices 112023=qDerivatives n m B
  first_arena : s.indices 112024=secondJetEnd n m B

def coreAddresses : List ℕ := cacheAddresses++[112020,112021,112022,112023,112024]

theorem CoreCache.transfer {n m poles left right q B : ℕ} {s t : MachineState}
    (h : CoreCache n m poles left right q B s)
    (hFrame : ∀ i,112000 ≤ i → i<112200 → t.indices i=s.indices i) :
    CoreCache n m poles left right q B t :=
  ⟨h.toCache.transfer hFrame,
    (hFrame _ (by decide) (by decide)).trans h.n_values,
    (hFrame _ (by decide) (by decide)).trans h.n_derivatives,
    (hFrame _ (by decide) (by decide)).trans h.q_values,
    (hFrame _ (by decide) (by decide)).trans h.q_derivatives,
    (hFrame _ (by decide) (by decide)).trans h.first_arena⟩

theorem CoreCache.after_setup {n m poles left right q B : ℕ} {s : MachineState}
    (h : CoreCache n m poles left right q B s) (args : List Assignment)
    (hout : ∀ a∈args,destination a ∉ coreAddresses) :
    CoreCache n m poles left right q B (run args s) := by
  have frame (i : ℕ) (hi : i ∈ coreAddresses) : (run args s).indices i=s.indices i := by
    apply run_index_outside
    intro a ha he
    exact hout a ha (he ▸ hi)
  have hBase : Cache n m poles left right q B (run args s) :=
    h.toCache.after_setup args (by
      intro a ha hmem
      exact hout a ha (by simp only [coreAddresses,List.mem_append];exact Or.inl hmem))
  exact ⟨hBase,(frame _ (by simp [coreAddresses])).trans h.n_values,
    (frame _ (by simp [coreAddresses])).trans h.n_derivatives,
    (frame _ (by simp [coreAddresses])).trans h.q_values,
    (frame _ (by simp [coreAddresses])).trans h.q_derivatives,
    (frame _ (by simp [coreAddresses])).trans h.first_arena⟩

theorem setup_frame (args : List Assignment) (s : MachineState)
    (hArgs : ∀ a∈args,destination a<42110 ∨ (112000 ≤ destination a ∧ destination a<112200))
    (i : ℕ) (hi : 42110 ≤ i) (hout : i<112000 ∨ 112300 ≤ i) :
    (run args s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha he
  have h:=hArgs a ha
  omega

theorem call_trace (op : Operation) (args : List Assignment)
    (n m poles left right q B a b output : ℕ) (x y : ℕ → ℂ) (s : MachineState)
    (hCache : CoreCache n m poles left right q B (run args {s with pc:=0}))
    (hCount : (run args {s with pc:=0}).indices 0=m)
    (hLeft : (run args {s with pc:=0}).indices 15=a)
    (hRight : (run args {s with pc:=0}).indices 16=b)
    (hOutput : (run args {s with pc:=0}).indices 17=output)
    (hA : a+2*m ≤ output) (hB : b+2*m ≤ output) (hAdmissible : admissible op m y)
    (hX : ∀ i<m,readComplex s.memory a i=x i)
    (hY : ∀ i<m,readComplex s.memory b i=y i) :
    ∃ ticks final,ChainExecution [program args,
        NLALocalIterationComplexBinaryAllocation.binaryProgram op] s ticks final ∧
      ticks ≤ NLALocalIterationComplexBinaryAllocation.timeBudget op m+args.length+2 ∧
      CoreCache n m poles left right q B final ∧
      NLALocalIterationComplexBinaryAllocation.Result op m output x y
        (run args {s with pc:=0}) final := by
  let u:=run args {s with pc:=0}
  have hmU : u.memory=s.memory:=run_memory _ _
  obtain ⟨heU,hhU,hpU⟩:=program_correct args {s with pc:=0} rfl
  obtain ⟨tk,final,heK,hhK,hpK,htK,hK⟩:=
    NLALocalIterationComplexBinaryAllocation.binaryProgram_correct op m a b output x y
      hA hB hAdmissible {u with pc:=0} rfl hCount hLeft hRight hOutput
      (by simpa only [hmU] using hX) (by simpa only [hmU] using hY)
  have hCore : CoreCache n m poles left right q B final :=
    hCache.transfer (fun i hi hj=>hK.indices i (by omega) (Or.inl hj))
  have hResult : NLALocalIterationComplexBinaryAllocation.Result op m output x y u final :=
    ⟨hK.count,hK.pointer,hK.end_pointer,hK.frontier,hK.values,hK.memory,hK.indices,hK.registers⟩
  let ticks:=args.length+1+(tk+1+0)
  have hTrace : ChainExecution [program args,
      NLALocalIterationComplexBinaryAllocation.binaryProgram op] s ticks final :=
    ChainExecution.cons _ _ s u final args.length _ heU hhU
      (ChainExecution.cons _ [] u final final tk 0 heK hhK (ChainExecution.nil final))
  exact ⟨ticks,final,hTrace,by dsimp [ticks];omega,hCore,hResult⟩

theorem call_memory {op : Operation} {args : List Assignment}
    {m output : ℕ} {x y : ℕ → ℂ} {s final : MachineState}
    (h : NLALocalIterationComplexBinaryAllocation.Result op m output x y
      (run args {s with pc:=0}) final) :
    ∀ z,z<output ∨ output+2*m ≤ z → final.memory z=s.memory z := by
  intro z hz
  exact (h.memory z hz).trans (congrFun (run_memory args _) z)

theorem call_frame {op : Operation} {args : List Assignment}
    {m output : ℕ} {x y : ℕ → ℂ} {s final : MachineState}
    (hArgs : ∀ a∈args,destination a<42110 ∨ (112000 ≤ destination a ∧ destination a<112200))
    (h : NLALocalIterationComplexBinaryAllocation.Result op m output x y
      (run args {s with pc:=0}) final) :
    ∀ i,42110 ≤ i → (i<112000 ∨ 112300 ≤ i) → final.indices i=s.indices i := by
  intro i hi hout
  have hOut : i<112200 ∨ 112300 ≤ i:=by omega
  exact (h.indices i (by omega) hOut).trans (setup_frame args _ hArgs i hi hout)

theorem call_reals {op : Operation} {args : List Assignment}
    {m output : ℕ} {x y : ℕ → ℂ} {s final : MachineState}
    (h : NLALocalIterationComplexBinaryAllocation.Result op m output x y
      (run args {s with pc:=0}) final) :
    ∀ i,8 ≤ i → final.registers i=s.registers i := by
  intro i hi
  exact (h.registers i hi).trans (congrFun (run_reals args _) i)

end NLALocalIterationScalarCauchyJetBinaryStages
end
