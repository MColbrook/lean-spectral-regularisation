module

/- Attributed source port of BatchedCoreRhsBatchPreparationWork; original pinned source SHA256 46ad47b100432921704cc783493eb27f33039dbb5e0b9fcab41ab8e06bfd6362. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreRhsBatchCacheWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreRhsBatchPreparation
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreTwoProductCache NLAFFTClientBatchedCoreTwoProductBuffers
open NLAFFTClientBatchedCoreRhsBatchData NLAFFTClientBatchedCoreRhsBatchProgram NLAFFTClientBatchedCoreRhsBatchCode
open NLAFFTClientBatchedCoreRhsBatchCache
variable {q R : ℕ}

theorem assignments_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (L : Layout) (args : List Assignment) (b next : ℕ) (hb : b<13)
    (hBlock : block K scheme b=call K scheme b next (program args))
    (hProtect : ∀ a∈args, destination a<18000 ∨ 18200 ≤ destination a)
    (hWrites : ∀ a∈args, destination a<22100)
    (s : MachineState) (hpc : s.pc=address K scheme b) (hc : Cached L s) :
    ∃ t, execute (rhsBatchProgram K scheme) (args.length+1) s=some t ∧
      t.pc=address K scheme next ∧ Cached L t ∧ t.memory=s.memory ∧ t.registers=s.registers ∧
      t.indices=(run args {s with pc:=0}).indices ∧
      (∀ i, 22100 ≤ i → t.indices i=s.indices i) := by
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
  start_eq : s.indices 22000=start
  remaining_eq : s.indices 22002=L.beta-start
  zero_eq : s.indices 22030=0
  one_eq : s.indices 22031=1
  two_eq : s.indices 22032=2
  three_eq : s.indices 22033=3
  four_eq : s.indices 22034=4

theorem clip_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (L : Layout) (start : ℕ) (s : MachineState) (hpc : s.pc=0)
    (hc : Cached L s) (hStart : s.indices 22000=start) :
    ∃ t, execute (rhsBatchProgram K scheme) 7 s=some t ∧ t.pc=address K scheme 1 ∧
      ClipReady L start t ∧ t.memory=s.memory ∧ t.registers=s.registers ∧
      (∀ i, 22100 ≤ i → t.indices i=s.indices i) := by
  have hp : s.pc=address K scheme 0 := by simpa [address] using hpc
  obtain ⟨t,he,ht,hc',hm,hr,hi,hh⟩:=assignments_execute K scheme L clipAssignments 0 1
    (by decide) rfl (by simp [clipAssignments,destination]) (by simp [clipAssignments,destination]) s hp hc
  refine ⟨t,he,ht,?_,hm,hr,hh⟩
  refine ⟨hc',?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp [hi,clipAssignments,run,applyAssignment,destination,value,hStart,hc.1.beta_eq]

theorem choose_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (L : Layout) (start : ℕ) (s : MachineState) (hpc : s.pc=address K scheme 1)
    (h : ClipReady L start s) :
    ∃ t, execute (rhsBatchProgram K scheme) 3 s=some t ∧ t.pc=address K scheme 4 ∧
      ClipReady L start t ∧ t.indices 22001=batchCount L start ∧
      t.memory=s.memory ∧ t.registers=s.registers ∧
      (∀ i, 22100 ≤ i → t.indices i=s.indices i) := by
  have hAt : (rhsBatchProgram K scheme)[address K scheme 1]?=
      some (.indexBranchLT 22002 18003 (address K scheme 2) (address K scheme 3)) := by
    rw [program_split K scheme 1 (by decide),←beforeBlocks_length K scheme 1 (by decide)]
    simp [block]
  by_cases hs : L.beta-start<L.channels
  · let u : MachineState:={s with pc:=address K scheme 2}
    have he1 : execute (rhsBatchProgram K scheme) 1 s=some u := by
      simp [execute,step,hpc,hAt,h.remaining_eq,h.cached.1.channels_eq,hs,u]
    obtain ⟨t,he,ht,hc,hm,hr,hi,hh⟩:=assignments_execute K scheme L shortAssignments 2 4
      (by decide) rfl (by simp [shortAssignments,destination]) (by simp [shortAssignments,destination])
      u rfl (cached_transfer L s u h.cached (fun _ _ _ => rfl))
    refine ⟨t,?_,ht,?_,?_,hm,hr,hh⟩
    · rw [show 3=1+(shortAssignments.length+1) by rfl,execute_add,he1,Option.bind_some]
      exact he
    · refine ⟨hc,?_,?_,?_,?_,?_,?_,?_⟩ <;>
        simp [hi,shortAssignments,run,applyAssignment,destination,value,u,
          h.start_eq,h.remaining_eq,h.zero_eq,h.one_eq,h.two_eq,h.three_eq,h.four_eq]
    · simp [hi,shortAssignments,run,applyAssignment,destination,value,u,
        h.remaining_eq,h.zero_eq,batchCount,Nat.min_eq_right (Nat.le_of_lt hs)]
  · let u : MachineState:={s with pc:=address K scheme 3}
    have he1 : execute (rhsBatchProgram K scheme) 1 s=some u := by
      simp [execute,step,hpc,hAt,h.remaining_eq,h.cached.1.channels_eq,hs,u]
    obtain ⟨t,he,ht,hc,hm,hr,hi,hh⟩:=assignments_execute K scheme L fullAssignments 3 4
      (by decide) rfl (by simp [fullAssignments,destination]) (by simp [fullAssignments,destination])
      u rfl (cached_transfer L s u h.cached (fun _ _ _ => rfl))
    refine ⟨t,?_,ht,?_,?_,hm,hr,hh⟩
    · rw [show 3=1+(fullAssignments.length+1) by rfl,execute_add,he1,Option.bind_some]
      exact he
    · refine ⟨hc,?_,?_,?_,?_,?_,?_,?_⟩ <;>
        simp [hi,fullAssignments,run,applyAssignment,destination,value,u,
          h.start_eq,h.remaining_eq,h.zero_eq,h.one_eq,h.two_eq,h.three_eq,h.four_eq]
    · simp [hi,fullAssignments,run,applyAssignment,destination,value,u,
        h.cached.1.channels_eq,h.zero_eq,batchCount,Nat.min_eq_left (Nat.le_of_not_gt hs)]

theorem layout_values (L : Layout) (start : ℕ) (s : MachineState)
    (h : ClipReady L start s) (hCount : s.indices 22001=batchCount L start) :
    BatchReady L start (run layoutAssignments s) := by
  refine ⟨cached_run L layoutAssignments s h.cached (by simp [layoutAssignments,destination]),
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp [layoutAssignments,run,applyAssignment,destination,value,tileBase,Nat.mul_assoc,
      h.start_eq,hCount,h.zero_eq,h.one_eq,h.two_eq,h.three_eq,h.four_eq,
      h.cached.1.beta_eq,h.cached.1.channels_eq,h.cached.1.precision_eq,h.cached.1.twice_eq,
      h.cached.1.outputCount_eq,h.cached.1.output_eq,h.cached.2.chunks_eq,h.cached.2.first_eq]

theorem preparation_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (L : Layout) (start : ℕ) (s : MachineState) (hpc : s.pc=0)
    (hc : Cached L s) (hStart : s.indices 22000=start) :
    ∃ t, execute (rhsBatchProgram K scheme) 22 s=some t ∧ t.pc=address K scheme 5 ∧
      BatchReady L start t ∧ t.memory=s.memory ∧ t.registers=s.registers ∧
      (∀ i, 22100 ≤ i → t.indices i=s.indices i) := by
  obtain ⟨a,ea,pa,ha,ma,ra,ia⟩:=clip_execute K scheme L start s hpc hc hStart
  obtain ⟨b,eb,pb,hb,cb,mb,rb,ib⟩:=choose_execute K scheme L start a pa ha
  obtain ⟨t,et,pt,_,mt,rt,it,ht⟩:=assignments_execute K scheme L layoutAssignments 4 5
    (by decide) rfl (by simp [layoutAssignments,destination]) (by simp [layoutAssignments,destination]) b pb hb.cached
  have hb0 : ClipReady L start {b with pc:=0} :=
    ⟨cached_transfer L b _ hb.cached (fun _ _ _ => rfl),hb.start_eq,hb.remaining_eq,
    hb.zero_eq,hb.one_eq,hb.two_eq,hb.three_eq,hb.four_eq⟩
  have hv:=layout_values L start {b with pc:=0} hb0 cb
  refine ⟨t,?_,pt,batch_transfer L start _ t hv (fun i _ => congrFun it i),
    mt.trans (mb.trans ma),rt.trans (rb.trans ra),?_⟩
  · rw [show 22=7+(3+(layoutAssignments.length+1)) by rfl,
      execute_add,ea,Option.bind_some,execute_add,eb,Option.bind_some]
    exact et
  · intro i hi
    exact (ht i hi).trans ((ib i hi).trans (ia i hi))

end NLAFFTClientBatchedCoreRhsBatchPreparation
