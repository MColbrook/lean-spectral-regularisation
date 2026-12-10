module


public import SpectralRegularisation.Implementation.RootAssemblyGridGapHeaderWork
public import SpectralRegularisation.Implementation.RootAssemblyGridGapLoopWork
public import SpectralRegularisation.Implementation.RootAssemblyGridGapRadiusSaveWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyGridRadius
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

def keptAt (s : MachineState) := readComplex s.memory (s.indices 40) (s.indices 96)
def gapAndSave := sequenceProgram (sequenceProgram gapStart gapLoop) radiusSave

structure Saved (s f : MachineState) : Prop where
  ix : ∀ j,j<91 ∨ j=95 ∨ j=96 ∨ j=97 ∨ 101≤j → f.indices j=s.indices j
  real : ∀ j,10≤j → f.registers j=s.registers j
  one : f.indices 92=1
  closest : ∃ j : ℕ, j < s.indices 0 ∧ oldAt s j≠keptAt s ∧
    (∀ k : ℕ, k < s.indices 0 → oldAt s k≠keptAt s → ‖keptAt s-oldAt s j‖≤‖keptAt s-oldAt s k‖) ∧
    f.memory=Function.update s.memory (s.indices 42+s.indices 96)
      (max 1 (2*(s.indices 0:ℝ)*l1 (keptAt s-oldAt s j)/s.registers 90))

theorem save_nearest (s : MachineState) (tpos : 0<s.registers 90)
    (existsOld : ∃ j : ℕ, j < s.indices 0 ∧ oldAt s j≠keptAt s ∧ distanceScore (keptAt s) (oldAt s j)<64) :
    ∃ t f,execute gapAndSave t {s with pc:=0}=some f ∧ Halted gapAndSave f ∧ t≤22*s.indices 0+25 ∧ Saved s f := by
  obtain ⟨g,eg,hg,h⟩:=gap_start s
  have g95:=h.ix 95 (by decide)
  obtain ⟨u,b,eb,hb,cu,bi⟩:=gap_loop g h.zero (h.ia.trans g95.symm) h.one h.score h.tax
  have e1:=execute_sequence gapStart gapLoop {s with pc:=0} g b 14 u eg hg eb
  have h1:=halted_sequence gapStart gapLoop b hb
  have hpoint : held g=keptAt s:=by
    simp [held,keptAt,readComplex,h.x,h.y]
  have hnodes : oldAt g=oldAt s:=by funext k;simp [oldAt,h.mem,g95]
  have b90 : b.registers 90=s.registers 90:=(bi.reals 90 (by decide)).trans (h.reals 90 (by decide))
  have b0 : b.indices 0=s.indices 0:=(bi.idx 0 (by decide) (by decide)).trans (h.ix 0 (by decide))
  have b99 : b.indices 99=s.indices 42+s.indices 96:=(bi.idx 99 (by decide) (by decide)).trans h.write
  have bm : b.memory=s.memory:=bi.mem.trans h.mem
  have best:=bi.best
  rw [hpoint,hnodes,h.n] at best
  obtain ⟨j,hj,hne,_,tax,near⟩:=best_final best existsOld
  obtain ⟨w,f,ef,hf,cw,m,idx,regs⟩:=radius_save b (by rw [b90];exact ne_of_gt tpos)
  have both:=execute_sequence (sequenceProgram gapStart gapLoop) radiusSave {s with pc:=0} _ f (14+1+u) w e1 h1 ef
  rw [h.n] at cu
  refine ⟨_,_,both,halted_sequence _ _ _ hf,by omega,?_,?_,?_,j,hj,hne,near,?_⟩
  · intro j hj
    exact (congrFun idx j).trans ((bi.idx j (by omega) (by omega)).trans (h.ix j hj))
  · intro j hj
    exact (regs j (by omega)).trans ((bi.reals j (by omega)).trans (h.reals j hj))
  · exact (congrFun idx 92).trans ((bi.idx 92 (by decide) (by decide)).trans h.one)
  · change f.memory=_
    simpa only [radiusValue,bm,b99,b0,tax,b90] using m

end NLARootAssemblyGridRadius
end
