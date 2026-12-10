module

/- Attributed source port of BatchedCoreLeafBatchPreparationWork; original pinned source SHA256 469f4afefa9c10afe15814e87075515cc178722c61936e60ddc1516e30a52e48. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreLeafBatchCacheWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreLeafBatchPreparation
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreLeafBatchData
open NLAFFTClientBatchedCoreLeafBatchProgram NLAFFTClientBatchedCoreLeafBatchCode NLAFFTClientBatchedCoreLeafBatchCache
variable {q R : ℕ}

theorem assignments_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (L : Layout) (args : List Assignment) (b next : ℕ) (hb : b<9)
    (hBlock : block K scheme b=call K scheme b next (program args))
    (hProtect : ∀ a∈args,destination a<24000 ∨ 24100≤destination a)
    (hWrites : ∀ a∈args,destination a<24200)
    (s : MachineState) (hpc : s.pc=address K scheme b) (hc : Cached L s) :
    ∃ t,execute (leafBatchProgram K scheme) (args.length+1) s=some t ∧
      t.pc=address K scheme next ∧ Cached L t ∧ t.memory=s.memory ∧ t.registers=s.registers ∧
      t.indices=(run args {s with pc:=0}).indices ∧
      (∀ i, 24200 ≤ i → t.indices i=s.indices i) := by
  let u:=run args {s with pc:=0}
  obtain ⟨he,hh,_⟩:=program_correct args {s with pc:=0} rfl
  refine ⟨callResult K scheme b next u,execute_call K scheme b next _ hb hBlock s u hpc _ he hh,rfl,
    ?_,run_memory args _,run_reals args _,rfl,?_⟩
  · apply cached_transfer L u _ (cached_run L args {s with pc:=0}
      (cached_transfer L s _ hc (fun _ _ _ => rfl)) hProtect)
    intro _ _ _
    rfl
  · intro i hi
    change (run args {s with pc:=0}).indices i=s.indices i
    apply run_index_outside
    intro a ha
    have hd:=hWrites a ha
    omega

structure ClipReady (L : Layout) (start : ℕ) (s : MachineState) : Prop where
  cached : Cached L s
  start_eq : s.indices 24100=start
  remaining_eq : s.indices 24102=L.beta-start

theorem clip_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (L : Layout) (start : ℕ) (s : MachineState) (hpc : s.pc=0)
    (hc : Cached L s) (hStart : s.indices 24100=start) :
    ∃ t,execute (leafBatchProgram K scheme) 2 s=some t ∧ t.pc=address K scheme 1 ∧
      ClipReady L start t ∧ t.memory=s.memory ∧ t.registers=s.registers ∧
      (∀ i, 24200 ≤ i → t.indices i=s.indices i) := by
  have hp : s.pc=address K scheme 0 := by simpa [address] using hpc
  obtain ⟨t,he,ht,hc',hm,hr,hi,hh⟩:=assignments_execute K scheme L clipAssignments 0 1
    (by decide) rfl (by simp [clipAssignments,destination]) (by simp [clipAssignments,destination]) s hp hc
  refine ⟨t,he,ht,⟨hc',?_,?_⟩,hm,hr,hh⟩ <;>
    simp [hi,clipAssignments,run,applyAssignment,destination,value,hStart,hc.beta_eq]

theorem choose_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (L : Layout) (start : ℕ) (s : MachineState) (hpc : s.pc=address K scheme 1)
    (h : ClipReady L start s) :
    ∃ t,execute (leafBatchProgram K scheme) 3 s=some t ∧ t.pc=address K scheme 4 ∧
      ClipReady L start t ∧ t.indices 24101=batchCount L start ∧
      t.memory=s.memory ∧ t.registers=s.registers ∧
      (∀ i, 24200 ≤ i → t.indices i=s.indices i) := by
  have hAt : (leafBatchProgram K scheme)[address K scheme 1]?=
      some (.indexBranchLT 24102 24000 (address K scheme 2) (address K scheme 3)) := by
    rw [program_split K scheme 1 (by decide),←beforeBlocks_length K scheme 1 (by decide)]
    simp [block]
  by_cases hs : L.beta-start<L.order
  · let u : MachineState:={s with pc:=address K scheme 2}
    have he1 : execute (leafBatchProgram K scheme) 1 s=some u := by
      simp [execute,step,hpc,hAt,h.remaining_eq,h.cached.order_eq,hs,u]
    obtain ⟨t,he,ht,hc,hm,hr,hi,hh⟩:=assignments_execute K scheme L shortAssignments 2 4
      (by decide) rfl (by simp [shortAssignments,destination]) (by simp [shortAssignments,destination])
      u rfl (cached_transfer L s u h.cached (fun _ _ _ => rfl))
    refine ⟨t,?_,ht,?_,?_,hm,hr,hh⟩
    · rw [show 3=1+(shortAssignments.length+1) by rfl,execute_add,he1,Option.bind_some]
      exact he
    · refine ⟨hc,?_,?_⟩ <;>
        simp [hi,shortAssignments,run,applyAssignment,destination,value,u,h.start_eq,h.remaining_eq]
    · simp [hi,shortAssignments,run,applyAssignment,destination,value,u,
        h.remaining_eq,h.cached.zero_eq,batchCount,Nat.min_eq_right (Nat.le_of_lt hs)]
  · let u : MachineState:={s with pc:=address K scheme 3}
    have he1 : execute (leafBatchProgram K scheme) 1 s=some u := by
      simp [execute,step,hpc,hAt,h.remaining_eq,h.cached.order_eq,hs,u]
    obtain ⟨t,he,ht,hc,hm,hr,hi,hh⟩:=assignments_execute K scheme L fullAssignments 3 4
      (by decide) rfl (by simp [fullAssignments,destination]) (by simp [fullAssignments,destination])
      u rfl (cached_transfer L s u h.cached (fun _ _ _ => rfl))
    refine ⟨t,?_,ht,?_,?_,hm,hr,hh⟩
    · rw [show 3=1+(fullAssignments.length+1) by rfl,execute_add,he1,Option.bind_some]
      exact he
    · refine ⟨hc,?_,?_⟩ <;>
        simp [hi,fullAssignments,run,applyAssignment,destination,value,u,h.start_eq,h.remaining_eq]
    · simp [hi,fullAssignments,run,applyAssignment,destination,value,u,
        h.cached.order_eq,h.cached.zero_eq,batchCount,Nat.min_eq_left (Nat.le_of_not_gt hs)]

theorem layout_values (L : Layout) (start : ℕ) (s : MachineState)
    (h : ClipReady L start s) (hCount : s.indices 24101=batchCount L start) :
    BatchReady L start (run layoutAssignments s) := by
  refine ⟨cached_run L layoutAssignments s h.cached (by simp [layoutAssignments,destination]),?_,?_,?_,?_⟩ <;>
    simp [layoutAssignments,run,applyAssignment,destination,value,twicePrecision,Nat.mul_assoc,
      h.start_eq,hCount,h.cached.channels_eq,h.cached.precision_eq,h.cached.right_eq,
      h.cached.outputCount_eq,h.cached.output_eq,h.cached.two_eq]

theorem preparation_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (L : Layout) (start : ℕ) (s : MachineState) (hpc : s.pc=0)
    (hc : Cached L s) (hStart : s.indices 24100=start) :
    ∃ t,execute (leafBatchProgram K scheme) 14 s=some t ∧ t.pc=address K scheme 5 ∧
      BatchReady L start t ∧ t.memory=s.memory ∧ t.registers=s.registers ∧
      (∀ i, 24200 ≤ i → t.indices i=s.indices i) := by
  obtain ⟨a,ea,pa,ha,ma,ra,ia⟩:=clip_execute K scheme L start s hpc hc hStart
  obtain ⟨b,eb,pb,hb,cb,mb,rb,ib⟩:=choose_execute K scheme L start a pa ha
  obtain ⟨t,et,pt,_,mt,rt,it,ht⟩:=assignments_execute K scheme L layoutAssignments 4 5
    (by decide) rfl (by simp [layoutAssignments,destination]) (by simp [layoutAssignments,destination]) b pb hb.cached
  have hb0 : ClipReady L start {b with pc:=0} :=
    ⟨cached_transfer L b _ hb.cached (fun _ _ _ => rfl),hb.start_eq,hb.remaining_eq⟩
  have hv:=layout_values L start {b with pc:=0} hb0 cb
  refine ⟨t,?_,pt,batch_transfer L start _ t hv (fun i _ => congrFun it i),
    mt.trans (mb.trans ma),rt.trans (rb.trans ra),?_⟩
  · rw [show 14=2+(3+(layoutAssignments.length+1)) by rfl,
      execute_add,ea,Option.bind_some,execute_add,eb,Option.bind_some]
    exact et
  · intro i hi
    exact (ht i hi).trans ((ib i hi).trans (ia i hi))

end NLAFFTClientBatchedCoreLeafBatchPreparation
