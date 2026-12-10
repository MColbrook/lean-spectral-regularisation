module

public import SpectralRegularisation.Implementation.RootBatchPrecisionRunHeaderWork
public import SpectralRegularisation.Implementation.RootBatchPrecisionGroupBoundaryWork
public import SpectralRegularisation.Implementation.RootBatchPrecisionRunEmissionSetupWork
public import SpectralRegularisation.Implementation.RootBatchPrecisionRunDescriptorWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace NLARootBatch.PrecisionGroups
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
  NLARootBatch.OccupiedGroups NLARootBatch.PrecisionRunEnd

def processPrecisionRun : Program := sequenceProgram readRunHeader
  (sequenceProgram scan (sequenceProgram prepareRunEmission emitRunDescriptor))

/-- One complete occupied run is read, scanned and physically published.
The original sorted array is an ordinary input memory span; no group end,
size or bit precision is supplied as a program input. -/
theorem process_precision_run {N source dest : ℕ} (level : Fin N → ℕ) (descending : Antitone level)
    (g : Fin (groupCount level)) (a : MachineState) (pc : a.pc = 0)
    (count : a.indices 180001 = N) (src : a.indices 180002 = source)
    (one : a.indices 180003 = 1) (three : a.indices 180004 = 3)
    (cursor : a.indices 180000 = runStart level g)
    (group : a.indices 180012 = g.val) (directory : a.indices 180013 = dest)
    (words : ∀ i : Fin N, a.memory (source+3*i.val) = -(level i : ℝ) ∧
      a.memory (source+3*i.val+2) = ((2^(level i) : ℕ) : ℝ)) :
    ∃ ticks f, execute processPrecisionRun ticks a = some f ∧ Halted processPrecisionRun f ∧
      f.indices 180000 = height level g ∧
      f.memory (dest+5*g.val) = (runStart level g : ℝ) ∧
      f.memory (dest+5*g.val+1) = (groupSize level g : ℝ) ∧
      f.memory (dest+5*g.val+2) = ((2^(groupLevel level g) : ℕ) : ℝ) ∧
      f.memory (dest+5*g.val+3) = (height level g : ℝ) ∧
      f.memory (dest+5*g.val+4) = (groupLevel level g : ℝ) ∧
      (∀ j, j < dest+5*g.val ∨ dest+5*g.val+5 ≤ j → f.memory j = a.memory j) ∧
      (∀ k, 132700 ≤ k → k ∉ [180000,180005,180010,180011,180014,180007,133005] → f.indices k = a.indices k) ∧
      (∀ k, 132700 ≤ k → k ∉ [180000,180001,180002,180004] → f.registers k = a.registers k) ∧
      f.indices 31 = a.indices 31 ∧ ticks ≤ 6*groupSize level g+59 := by
  have split := height_run_start_size level g
  have size := group_size_positive level g
  have bound := height_le_dimension level g
  let first : Fin N := ⟨runStart level g,by omega⟩
  have firstLevel : level first = groupLevel level g :=
    (in_group_iff_interval level descending g first).mpr ⟨le_refl _,by change runStart level g < height level g; omega⟩
  obtain ⟨h,eh,hh,hm,hs,hz,hkey,hbits,hi,hr,hfront⟩ := read_run_header a pc three
  rw [src,cursor] at hkey hbits
  have keyValue : h.registers 180000 = -(groupLevel level g : ℝ) :=
    hkey.trans ((words first).1.trans (congrArg (fun b : ℕ => -(b : ℝ)) firstLevel))
  have bitValue : h.registers 180002 = ((2^(groupLevel level g) : ℕ) : ℝ) := by
    exact hbits.trans ((words first).2.trans (congrArg (fun b : ℕ => ((2^b : ℕ) : ℝ)) firstLevel))
  let h0 := {h with pc := 0}
  have cfg : Config N source (-(groupLevel level g : ℝ)) h0 := by
    refine ⟨?_,?_,?_,?_,keyValue⟩
    · exact (hi _ (by decide) (by decide) (by decide) (by decide)).trans count
    · exact (hi _ (by decide) (by decide) (by decide) (by decide)).trans src
    · exact (hi _ (by decide) (by decide) (by decide) (by decide)).trans one
    · exact (hi _ (by decide) (by decide) (by decide) (by decide)).trans three
  have hcursor : h0.indices 180000 = runStart level g :=
    (hi _ (by decide) (by decide) (by decide) (by decide)).trans cursor
  have sourceWords (i : Fin N) : h0.memory (source+3*i.val) = -(level i : ℝ) := by
    change h.memory _ = _
    rw [hm]
    exact (words i).1
  obtain ⟨t,b,eb,hb,bpc,done,bc,bm,bi,br,clock⟩ :=
    scan_occupied_group level descending g h0 cfg rfl hcursor sourceWords
  have bKeep (k : ℕ) (large : 132700 ≤ k) (outside : k ∉ [180000,180005,180010,180014,133005]) :
      b.indices k = a.indices k := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at outside
    rcases outside with ⟨nc,nt,ns,nz,na⟩
    exact (bi k nc nt).trans (hi k large ns nz na)
  have saved : b.indices 180010 = runStart level g :=
    (bi _ (by decide) (by decide)).trans (hs.trans cursor)
  have bg : b.indices 180012 = g.val := (bKeep _ (by decide) (by decide)).trans group
  have bd : b.indices 180013 = dest := (bKeep _ (by decide) (by decide)).trans directory
  have bk : b.registers 180000 = -(groupLevel level g : ℝ) := (br _ (by decide)).trans keyValue
  have bb : b.registers 180002 = ((2^(groupLevel level g) : ℕ) : ℝ) := (br _ (by decide)).trans bitValue
  let b0 := {b with pc := 0}
  obtain ⟨c,ec,hc,cm,cw,ca,cl,ci,cr⟩ := prepare_run_emission b0 rfl
  have address : c.indices 133005 = dest+5*g.val := by simpa only [b0,bd,bg] using ca
  have cstart : c.indices 180010 = runStart level g :=
    (ci _ (by decide) (by decide) (by decide)).trans saved
  have cheight : c.indices 180000 = height level g :=
    (ci _ (by decide) (by decide) (by decide)).trans done
  have csize : c.indices 180011 = groupSize level g := by
    have difference : height level g-runStart level g = groupSize level g := by omega
    simpa only [b0,done,saved,difference] using cw
  have cbits : c.registers 180002 = ((2^(groupLevel level g) : ℕ) : ℝ) :=
    (cr _ (by decide)).trans bb
  have clevel : c.registers 180004 = (groupLevel level g : ℝ) := by simpa only [b0,bk,neg_neg] using cl
  let c0 := {c with pc := 0}
  obtain ⟨d,ed,hd,dn,dr,dm,di,dd,dfront⟩ := emit_run_descriptor c0 rfl
  let inner := relocateState prepareRunEmission.length d
  have innerRun : execute (sequenceProgram prepareRunEmission emitRunDescriptor) 37 b0 = some inner :=
    execute_sequence _ _ _ _ _ 7 29 ec hc ed
  have innerHalt : Halted (sequenceProgram prepareRunEmission emitRunDescriptor) inner := halted_sequence _ _ _ hd
  let middle := relocateState scan.length inner
  have middleRun : execute (sequenceProgram scan (sequenceProgram prepareRunEmission emitRunDescriptor))
      (t+1+37) h0 = some middle := execute_sequence _ _ _ _ _ t 37 eb hb innerRun
  have middleHalt : Halted (sequenceProgram scan (sequenceProgram prepareRunEmission emitRunDescriptor)) middle :=
    halted_sequence _ _ _ innerHalt
  let f := relocateState readRunHeader.length middle
  have run : execute processPrecisionRun (15+1+(t+1+37)) a = some f :=
    execute_sequence _ _ _ _ _ 15 (t+1+37) eh hh middleRun
  have stop : Halted processPrecisionRun f := halted_sequence _ _ _ middleHalt
  have finalMemory : f.memory = d.memory := by simp [f,middle,inner,relocateState]
  have finalIndices : f.indices = d.indices := by simp [f,middle,inner,relocateState]
  have finalReals : f.registers = d.registers := by simp [f,middle,inner,relocateState]
  refine ⟨_,f,run,stop,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,by omega⟩
  · rw [finalIndices]
    exact (di _ (by decide)).trans cheight
  · rw [finalMemory]
    have word := dn (0,180010) (by simp [runNaturalFields])
    simpa only [c0,address,cstart,Nat.add_zero] using word
  · rw [finalMemory]
    have word := dn (1,180011) (by simp [runNaturalFields])
    simpa only [c0,address,csize] using word
  · rw [finalMemory]
    have word := dr (2,180002) (by simp [runRealFields])
    simpa only [c0,address,cbits] using word
  · rw [finalMemory]
    have word := dn (3,180000) (by simp [runNaturalFields])
    simpa only [c0,address,cheight] using word
  · rw [finalMemory]
    have word := dr (4,180004) (by simp [runRealFields])
    simpa only [c0,address,clevel] using word
  · intro j outside
    rw [finalMemory]
    have untouched := dm j (by simpa only [c0,address] using outside)
    exact untouched.trans (congrFun (cm.trans (bm.trans hm)) j)
  · intro k large outside
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at outside
    rcases outside with ⟨nc,nt,ns,nw,nz,nf,na⟩
    rw [finalIndices]
    apply (di k large).trans
    apply (ci k nw nf na).trans
    exact bKeep k large (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨nc,nt,ns,nz,na⟩)
  · intro k large outside
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at outside
    rcases outside with ⟨nk,nr,nb,nl⟩
    rw [finalReals]
    exact (dd k large).trans ((cr k nl).trans ((br k nr).trans (hr k large nk nb)))
  · rw [finalIndices]
    exact dfront.trans ((ci _ (by decide) (by decide) (by decide)).trans
      ((bi _ (by decide) (by decide)).trans hfront))

end NLARootBatch.PrecisionGroups
end
