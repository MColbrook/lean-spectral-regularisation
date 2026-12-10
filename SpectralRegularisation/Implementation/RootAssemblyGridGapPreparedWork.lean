module


public import SpectralRegularisation.Implementation.RootAssemblyGridGapRadiiWork
public import SpectralRegularisation.Implementation.RootAssemblyGridGapArgsWork
public import SpectralRegularisation.Implementation.RootAssemblyGridSizeRootWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyGridRadius
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence

def prepareRadii := sequenceProgram (sequenceProgram sqrtProgram (program radiusArgs)) radiiCode

structure RadiusReady (s f : MachineState) (p ell n : ℕ) (σ : ℕ→ℝ) : Prop where
  dim : f.indices 0=n
  child : f.indices 114013=ell
  client : f.indices 150100=s.indices 150100
  vbase : f.indices 40=s.indices 40
  rbase : f.indices 42=s.indices 31
  frontier : f.indices 31=s.indices 31+p
  delta : f.registers 90000=s.registers 90000
  tlo : Real.sqrt ell≤f.registers 90
  thi : f.registers 90≤2*Real.sqrt ell
  data : ∀ i : ℕ, i < p → ∃ tau : ℝ, σ i≤tau ∧ tau≤2*σ i ∧
    f.memory (s.indices 31+i)=max 1 (2*(n:ℝ)*tau/f.registers 90)
  memory : ∀ j,j<s.indices 31 ∨ s.indices 31+p≤j → f.memory j=s.memory j
  high : ∀ j,101≤j → f.indices j=s.indices j ∧ f.registers j=s.registers j

theorem prepared (s : MachineState) (p ell n : ℕ) (hn : p+ell=n) (he : 0<ell)
    (nword : s.indices 0=n) (eword : s.indices 114013=ell) (σ : ℕ→ℝ)
    (vBefore : s.indices 40+2*p≤s.indices 31) (oBefore : s.indices 120004+2*n≤s.indices 31)
    (nears : ∀ i : ℕ, i < p → Nearest (valueAt s i) (fun j=>readComplex s.memory (s.indices 120004) j) n (σ i)) :
    ∃ steps f,execute prepareRadii steps {s with pc:=0}=some f ∧ Halted prepareRadii f ∧
      steps ≤ 6*ell+p*(22*n+29)+16 ∧ RadiusReady s f p ell n σ := by
  obtain ⟨a,h,eh,hh,ca,lo,hi,m,ix,reg⟩:=sqrt_run s (by omega)
  rw [eword] at ca lo hi
  obtain ⟨g,eg,hg,k0,old,pw,base,front,gi,gm,gr⟩:=radius_start h
  have e1:=execute_sequence sqrtProgram (program radiusArgs) {s with pc:=0} h g a 5 eh hh eg
  have h1:=halted_sequence sqrtProgram (program radiusArgs) g hg
  have parentIx (j : ℕ) (hj : j<80 ∨ 85≤j) (j31 : j≠31) (j42 : j≠42) (j95 : j≠95) (j96 : j≠96) (j97 : j≠97) :
      g.indices j=s.indices j := (gi j j31 j42 j95 j96 j97).trans (ix j hj)
  have dn : g.indices 0=n := (parentIx 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans nword
  have de : g.indices 114013=ell := (parentIx 114013 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans eword
  have base' : g.indices 42=s.indices 31:=base.trans (ix 31 (by decide))
  have V:=parentIx 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have pointers : g.indices 95=s.indices 120004 := old.trans (ix 120004 (by decide))
  have slots : g.indices 97=p:=by rw [pw,ix 0 (by decide),ix 114013 (by decide),nword,eword];omega
  have free : g.indices 31=s.indices 31+p:=by rw [front,ix 31 (by decide),ix 0 (by decide),ix 114013 (by decide),nword,eword];omega
  have memory : g.memory=s.memory:=gm.trans m
  have rl : Real.sqrt ell≤g.registers 90:=by rw [gr];exact lo
  have rh : g.registers 90≤2*Real.sqrt ell:=by rw [gr];exact hi
  have pos : 0<g.registers 90:=(Real.sqrt_pos.mpr (by exact_mod_cast he)).trans_le rl
  obtain ⟨b,f,ef,hf,cb,out⟩:=radii_run g σ k0 (by rw [V,slots,base'];exact vBefore)
    (by rw [pointers,dn,base'];exact oBefore) pos (by
      intro i hi
      have og : oldAt g=(fun j=>readComplex s.memory (s.indices 120004) j):=by funext j;simp [oldAt,memory,pointers]
      rw [og,dn];simpa only [valueAt,memory,V] using nears i (by omega))
  have both:=execute_sequence (sequenceProgram sqrtProgram (program radiusArgs)) radiiCode {s with pc:=0} _ f (a+1+5) b e1 h1 ef
  rw [slots,dn] at cb
  have word (j : ℕ) (hj : stable j) :=out.ix j hj
  have real90:=out.real 90 (by decide)
  refine ⟨_,_,both,halted_sequence _ _ _ hf,by omega,(word 0 (by unfold stable;decide)).trans dn,
    (word 114013 (by unfold stable;decide)).trans de,?_,(word 40 (by unfold stable;decide)).trans V,
    (word 42 (by unfold stable;decide)).trans base',(word 31 (by unfold stable;decide)).trans free,?_,?_,?_,?_,?_,?_⟩
  · exact (word 150100 (by unfold stable;decide)).trans (parentIx 150100 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact (out.real 90000 (by decide)).trans ((congrFun gr 90000).trans (reg 90000 (by decide)))
  · change Real.sqrt ell≤f.registers 90;rw [real90];exact rl
  · change f.registers 90≤2*Real.sqrt ell;rw [real90];exact rh
  · intro j hj
    obtain ⟨tau,lb,ub,ev⟩:=out.values j (by omega)
    exact ⟨tau,lb,ub,by change f.memory _=_;simpa only [relocateState,base',dn,real90] using ev⟩
  · intro j hj;exact (out.frame j (by simpa only [base',slots] using hj)).trans (congrFun memory j)
  · intro j hj
    exact ⟨(word j (by unfold stable;omega)).trans (parentIx j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)),
      (out.real j (by omega)).trans ((congrFun gr j).trans (reg j (by omega)))⟩

end NLARootAssemblyGridRadius
end
