module


public import SpectralRegularisation.Implementation.RootAssemblyGridCompactMemoryWork
public import SpectralRegularisation.Implementation.RootAssemblyGridCompactStartWork
public import SpectralRegularisation.Implementation.RootAssemblyCountedScanWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyGridCompact
open DeterministicSpectralRegularisation NLARootAssemblyRetainedLabels NLABalancedRecoveryStageSequence

def old (s : MachineState) (i : ℕ) := readComplex s.memory (s.indices 120004) i
def score (s : MachineState) (i : Fin (s.indices 0)) := s.memory (s.indices 114011+2*i.val)
def kept (s : MachineState) (k : ℕ) := labels (score s) ((s.registers 114001)^2) k

structure Accum (s g f : MachineState) (k : ℕ) : Prop where
  ctr : f.indices 102=k
  old : f.indices 104=s.indices 120004+2*k
  scores : f.indices 105=s.indices 114011+2*k
  dest : f.indices 106=s.indices 31+2*(kept s k).length
  count : f.indices 109=(kept s k).length
  ix : ∀ j,j≠102 → j≠104 → j≠105 → j≠106 → j≠109 → f.indices j=g.indices j
  real : ∀ j,3≤j → f.registers j=g.registers j
  memory : Packed s.memory f.memory (s.indices 31) (fun i : Fin (s.indices 0)=>NLARootAssemblyGridCompact.old s i) (kept s k)

theorem compact_step {s g f : MachineState} {k : ℕ} (hdr : Header s g) (h : Accum s g f k)
    (lt : k<s.indices 0) (oldBefore : s.indices 120004+2*s.indices 0≤s.indices 31)
    (scoreBefore : s.indices 114011+2*s.indices 0≤s.indices 31) :
    ∃ t z,execute gatherOne t {f with pc:=0}=some z ∧ Halted gatherOne z ∧ t≤13 ∧ Accum s g z (k+1) := by
  let lab : Fin (s.indices 0):=⟨k,lt⟩
  have one:=(h.ix 107 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hdr.one
  have two:=(h.ix 108 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hdr.two
  obtain ⟨t,z,ex,hz,ct,next⟩:=gather_one f one two
  have cut : pick f ↔ score s lab≤(s.registers 114001)^2:=by
    simp only [pick,h.scores,h.real 10 (by decide),hdr.threshold,score,lab,
      h.memory.frame _ (Or.inl (show s.indices 114011+2*k<s.indices 31 by omega))]
  have startOld (d : ℕ) (hd : d≤1) : f.memory (s.indices 120004+2*k+d)=s.memory (s.indices 120004+2*k+d) :=
    h.memory.frame _ (Or.inl (by omega))
  refine ⟨t,z,ex,hz,ct,next.ctr.trans (by rw [h.ctr]),next.old.trans (by rw [h.old];omega),
    next.scores.trans (by rw [h.scores];omega),?_,?_,fun j a b c d e=>(next.ix j a b c d e).trans (h.ix j a b c d e),
    fun j a=>(next.real j a).trans (h.real j a),?_⟩
  · rw [next.dest,h.dest]
    by_cases keep : score s lab≤(s.registers 114001)^2
    · simp [kept,labels,lt,show score s ⟨k,lt⟩≤(s.registers 114001)^2 from keep,cut.mpr keep];omega
    · simp [kept,labels,lt,show ¬score s ⟨k,lt⟩≤(s.registers 114001)^2 from keep,show ¬pick f from fun y=>keep (cut.mp y)]
  · rw [next.count,h.count]
    by_cases keep : score s lab≤(s.registers 114001)^2
    · simp [kept,labels,lt,show score s ⟨k,lt⟩≤(s.registers 114001)^2 from keep,cut.mpr keep]
    · simp [kept,labels,lt,show ¬score s ⟨k,lt⟩≤(s.registers 114001)^2 from keep,show ¬pick f from fun y=>keep (cut.mp y)]
  · by_cases keep : score s lab≤(s.registers 114001)^2
    · have add : kept s (k+1)=kept s k++[lab]:=by simp [kept,labels,lt,show score s ⟨k,lt⟩≤(s.registers 114001)^2 from keep,lab]
      have m : z.memory=appendWords f.memory (s.indices 31+2*(kept s k).length) (old s lab) := by
        simp only [next.mem,if_pos (cut.mpr keep),h.dest,h.old,appendWords,old,readComplex,lab]
        rw [show f.memory (s.indices 120004+2*k)=s.memory (s.indices 120004+2*k) from startOld 0 (by decide),startOld 1 (by decide)]
      rw [add,m];exact packed_append h.memory lab
    · have stay : kept s (k+1)=kept s k:=by simp [kept,labels,lt,show ¬score s ⟨k,lt⟩≤(s.registers 114001)^2 from keep]
      rw [stay,next.mem,if_neg (fun y=>keep (cut.mp y))];exact h.memory

def compactLoop := NLARootAssemblyCountedScan.loopCode 102 103 gatherOne
def compact := sequenceProgram compactStart compactLoop

theorem compact_run (s : MachineState) (oldBefore : s.indices 120004+2*s.indices 0≤s.indices 31)
    (scoreBefore : s.indices 114011+2*s.indices 0≤s.indices 31) :
    ∃ steps f,execute compact steps {s with pc:=0}=some f ∧ Halted compact f ∧ steps≤15*s.indices 0+15 ∧
      f.indices 40=s.indices 31 ∧ f.indices 31=s.indices 31+2*s.indices 0 ∧
      (∀ j,j≠31 → j≠40 → (j<102 ∨ 111≤j) → f.indices j=s.indices j) ∧
      (∀ j,11≤j → f.registers j=s.registers j) ∧
      Packed s.memory f.memory (s.indices 31) (fun i : Fin (s.indices 0)=>old s i) (kept s (s.indices 0)) := by
  obtain ⟨g,eg,hg,h⟩:=compact_start s
  have inv : Accum s g g 0:=by
    refine ⟨h.ctr,by simpa using h.old,by simpa using h.score,by simpa [kept,labels] using h.dest,
      by simpa [kept,labels] using h.count,fun _ _ _ _ _ _=>rfl,fun _ _=>rfl,?_⟩
    rw [h.mem];exact packed_empty _ _ _
  obtain ⟨t,z,ex,hz,ct,c⟩:=NLARootAssemblyCountedScan.bounded 102 103 (s.indices 0) 13 gatherOne
    (fun k f=>Accum s g f k) (fun _ _ _ a=>⟨a.ctr,a.old,a.scores,a.dest,a.count,a.ix,a.real,a.memory⟩)
    (fun _ _ a=>⟨a.ctr,(a.ix 103 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.n⟩)
    (fun _ _ lt a=>compact_step h a lt oldBefore scoreBefore) (s.indices 0) 0 g (by simp) inv
  have both:=execute_sequence compactStart compactLoop {s with pc:=0} g z 13 t eg hg ex
  refine ⟨_,_,both,halted_sequence _ _ _ hz,by omega,?_,?_,?_,?_,c.memory⟩
  · exact (c.ix 40 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.data
  · exact (c.ix 31 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.free
  · intro j a b d;exact (c.ix j (by omega) (by omega) (by omega) (by omega) (by omega)).trans (h.ix j a b d)
  · intro j hj;exact (c.real j (by omega)).trans (h.reals j (by omega))

end NLARootAssemblyGridCompact
end
