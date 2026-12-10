module

/- Attributed source port of BatchedCoreLeafRepackPreparationWork; original pinned source SHA256 ccc938845986ed7149fc518e080c9f8507ca68d9cfdd8ab615fe82223098a194. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreLeafRepackCacheWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreLeafRepackPreparation
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreLeafRepackData
open NLAFFTClientBatchedCoreLeafRepackProgram NLAFFTClientBatchedCoreLeafRepackCode NLAFFTClientBatchedCoreLeafRepackCache

theorem assignments_execute (args : List Assignment) (b next : ℕ) (hb : b<8)
    (hBlock : block b=call b next (program args)) (hWrites : ∀ a∈args,destination a<25200)
    (s : MachineState) (hpc : s.pc=address b) :
    ∃ t,execute repackProgram (args.length+1) s=some t ∧ t.pc=address next ∧
      t.memory=s.memory ∧ t.registers=s.registers ∧ t.indices=(run args {s with pc:=0}).indices ∧
      (∀ i,25200 ≤ i → t.indices i=s.indices i) := by
  let u:=run args {s with pc:=0}
  obtain ⟨he,hh,_⟩:=program_correct args {s with pc:=0} rfl
  refine ⟨callResult b next u,execute_call b next _ hb hBlock s u hpc _ he hh,rfl,
    run_memory args _,run_reals args _,rfl,?_⟩
  intro i hi
  change (run args {s with pc:=0}).indices i=s.indices i
  apply run_index_outside
  intro a ha
  have hd:=hWrites a ha
  omega

theorem root_execute (L : Layout) (s : MachineState) (hpc : s.pc=0) (hi : Inputs L s) :
    ∃ t,execute repackProgram 20 s=some t ∧ t.pc=address 1 ∧ RootCached L t ∧
      t.memory=s.memory ∧ t.registers=s.registers ∧
      (∀ i,25200 ≤ i → t.indices i=s.indices i) := by
  have hp : s.pc=address 0 := by simpa [address] using hpc
  obtain ⟨t,he,ht,hm,hr,it,hh⟩:=assignments_execute rootAssignments 0 1 (by decide) rfl
    (by simp [rootAssignments,destination]) s hp
  have hi0 : Inputs L {s with pc:=0} :=
    ⟨hi.order_eq,hi.alpha_eq,hi.beta_eq,hi.channels_eq,hi.precision_eq,hi.weightCount_eq,
      hi.outputCount_eq,hi.shift_eq,hi.mode_eq,hi.weights_eq,hi.left_eq,hi.right_eq,
      hi.output_eq,hi.buffer_eq,hi.arena_eq⟩
  refine ⟨t,he,ht,root_transfer L _ t (root_values L _ hi0) (fun i _ _ => congrFun it i),hm,hr,hh⟩

theorem layout_execute (L : Layout) (s : MachineState) (hpc : s.pc=address 1) (h : RootCached L s) :
    ∃ t,execute repackProgram 13 s=some t ∧ t.pc=address 2 ∧ Ready L t ∧
      t.memory=s.memory ∧ t.registers=s.registers ∧
      (∀ i,25200 ≤ i → t.indices i=s.indices i) := by
  obtain ⟨t,he,ht,hm,hr,it,hh⟩:=assignments_execute layoutAssignments 1 2 (by decide) rfl
    (by simp [layoutAssignments,destination]) s hpc
  have h0 : RootCached L {s with pc:=0} :=root_transfer L s _ h (fun _ _ _ => rfl)
  exact ⟨t,he,ht,ready_transfer L _ t (layout_values L _ h0) (fun i _ => congrFun it i),hm,hr,hh⟩

theorem prefix_execute (L : Layout) (s : MachineState) (hpc : s.pc=0) (hi : Inputs L s) :
    ∃ t,execute repackProgram 33 s=some t ∧ t.pc=address 2 ∧ Ready L t ∧
      t.memory=s.memory ∧ t.registers=s.registers ∧
      (∀ i,25200 ≤ i → t.indices i=s.indices i) := by
  obtain ⟨a,ea,pa,ha,ma,ra,ia⟩:=root_execute L s hpc hi
  obtain ⟨t,et,pt,ht,mt,rt,it⟩:=layout_execute L a pa ha
  refine ⟨t,?_,pt,ht,mt.trans ma,rt.trans ra,?_⟩
  · rw [show 33=20+13 by rfl,execute_add,ea,Option.bind_some]
    exact et
  · intro i his
    exact (it i his).trans (ia i his)

theorem arguments_execute (L : Layout) (args : List Assignment) (b next : ℕ) (hb : b<8)
    (hBlock : block b=call b next (program args)) (hWrites : ∀ a∈args,destination a<25000)
    (s : MachineState) (hpc : s.pc=address b) (h : Ready L s) :
    ∃ t,execute repackProgram (args.length+1) s=some t ∧ t.pc=address next ∧ Ready L t ∧
      t.memory=s.memory ∧ t.registers=s.registers ∧ t.indices=(run args {s with pc:=0}).indices ∧
      (∀ i,25200 ≤ i → t.indices i=s.indices i) := by
  obtain ⟨t,he,ht,hm,hr,it,hh⟩:=assignments_execute args b next hb hBlock
    (by intro a ha;have hd:=hWrites a ha;omega) s hpc
  have h0 : Ready L {s with pc:=0} :=ready_transfer L s _ h (fun _ _ => rfl)
  exact ⟨t,he,ht,ready_transfer L _ t (ready_run L args _ h0 hWrites) (fun i _ => congrFun it i),hm,hr,it,hh⟩

theorem return_execute (L : Layout) (s : MachineState) (hpc : s.pc=address 6) (h : Ready L s) :
    ∃ t,execute repackProgram 16 s=some t ∧ Halted repackProgram t ∧ t.pc=address 7 ∧
      Ready L t ∧ Inputs (leafLayout L) t ∧ t.memory=s.memory ∧ t.registers=s.registers ∧
      (∀ i,25200 ≤ i → t.indices i=s.indices i) := by
  obtain ⟨t,he,ht,hr,hm,hre,it,hh⟩:=arguments_execute L returnAssignments 6 7 (by decide) rfl
    (by simp [returnAssignments,destination]) s hpc h
  have h0 : Ready L {s with pc:=0} :=ready_transfer L s _ h (fun _ _ => rfl)
  have hv:=return_values L _ h0
  refine ⟨t,he,program_halted t ht,ht,hr,?_,hm,hre,hh⟩
  constructor <;> simp only [it]
  · exact hv.order_eq
  · exact hv.alpha_eq
  · exact hv.beta_eq
  · exact hv.channels_eq
  · exact hv.precision_eq
  · exact hv.weightCount_eq
  · exact hv.outputCount_eq
  · exact hv.shift_eq
  · exact hv.mode_eq
  · exact hv.weights_eq
  · exact hv.left_eq
  · exact hv.right_eq
  · exact hv.output_eq
  · exact hv.buffer_eq
  · exact hv.arena_eq

end NLAFFTClientBatchedCoreLeafRepackPreparation
