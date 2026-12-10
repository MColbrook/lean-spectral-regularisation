module

public import SpectralRegularisation.Implementation.RootBatchReferenceEmitGeometricTermWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.GroupDriver NLANaturalIndexCode
def termIndexChanges:List ℕ:=[181220,183048,190406]
def termRealChanges:List ℕ:=[190401,190402,190407,190408,190409]
def GeometricPrefix (base:ℕ) (c u:ℂ) (a:MachineState) (j:ℕ) (s:MachineState):Prop:=
  termAt s=c*u^j ∧ (∀ i,i<j → NLAPolynomialDegree.readComplex s.memory base i=c*u^i) ∧
  (∀ z,z<base ∨ base+2*j≤z → s.memory z=a.memory z) ∧
  (∀ k,k∉termIndexChanges → s.indices k=a.indices k) ∧
  ∀ k,k∉termRealChanges → s.registers k=a.registers k

theorem geometric_term_step (n base:ℕ) (c u:ℂ) (a:MachineState) (ratio:ratioAt a=u) (dst:a.indices 190405=base):
    StepContract emitGeometricTerm n (GeometricPrefix base c u a) (fun _=>12):=by
  intro j more s atJ hist
  obtain ⟨now,past,away,ix,rx⟩:=hist
  obtain ⟨f,ex,halt,word,nxt,keep,index,register⟩:=emit_geometric_term s atJ.pc atJ.one
  rw [(ix _ (by decide)).trans dst,atJ.number] at word keep
  have ru:ratioAt s=u:=by
    rw [←ratio];apply Complex.ext
    · exact rx _ (by decide)
    · exact rx _ (by decide)
  refine ⟨_,_,ex,halt,(index _ (by decide)).trans atJ.number,(index _ (by decide)).trans atJ.count,
    (index _ (by decide)).trans atJ.one,?_,le_rfl⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · change termAt f=c*u^(j+1);rw [nxt,ru,now,pow_succ,mul_assoc]
  · intro i lt;change NLAPolynomialDegree.readComplex f.memory base i=c*u^i
    rcases Nat.eq_or_lt_of_le (show i≤j by omega) with eq|small
    · subst i;exact (by simpa [NLAPolynomialDegree.readComplex] using word.trans now)
    · apply Eq.trans _ (past i small)
      apply Complex.ext
      · change f.memory (base+2*i)=s.memory (base+2*i);exact keep _ (Or.inl (by omega))
      · change f.memory (base+2*i+1)=s.memory (base+2*i+1);exact keep _ (Or.inl (by omega))
  · intro z out;change f.memory z=_;exact (keep z (by omega)).trans (away z (by omega))
  · intro k out
    have k1:k≠181220:=by intro eq;subst k;exact out (by decide)
    have k2:k≠190406:=by intro eq;subst k;exact out (by decide)
    exact (after_group_index_frame _ _ k1).trans ((index _ k2).trans (ix _ out))
  · intro k out;exact (register k out).trans (rx k out)

theorem emit_geometric_series (n:ℕ) (a:MachineState) (pc:a.pc=0) (count:a.indices 180012=n):
    ∃ t f,execute (countedGroups emitGeometricTerm) t a=some f ∧ Halted (countedGroups emitGeometricTerm) f ∧
      t≤14*n+4 ∧ (∀ i,i<n → NLAPolynomialDegree.readComplex f.memory (a.indices 190405) i=termAt a*(ratioAt a)^i) ∧
      termAt f=termAt a*(ratioAt a)^n ∧
      (∀ z,z<a.indices 190405 ∨ a.indices 190405+2*n≤z → f.memory z=a.memory z) ∧
      (∀ k,k∉termIndexChanges → f.indices k=a.indices k) ∧ ∀ k,k∉termRealChanges → f.registers k=a.registers k:=by
  have ini:GeometricPrefix (a.indices 190405) (termAt a) (ratioAt a) a 0 (groupStart a):=by
    refine ⟨?_,by intro j bound;omega,?_,?_,?_⟩
    · simp only [pow_zero,mul_one];rfl
    · intro z _;exact congrFun (run_memory groupSetup a) z
    · intro k out;have h1:k≠181220:=by intro eq;subst k;exact out (by decide)
      have h2:k≠183048:=by intro eq;subst k;exact out (by decide)
      simp [groupStart,groupSetup,run,applyAssignment,destination,value,Function.update_apply,h1,h2]
    · intro k _;exact congrFun (run_reals groupSetup a) k
  obtain ⟨times,f,_,_,_,hist,run,halt,cost⟩:=execute_counted_groups _ n _ _
    (geometric_term_step n (a.indices 190405) (termAt a) (ratioAt a) a rfl rfl) a pc count ini
  obtain ⟨last,all,mem,ix,rx⟩:=hist
  refine ⟨_,_,run,halt,?_,all,last,mem,ix,rx⟩
  simp only [Finset.sum_const,Finset.card_range,smul_eq_mul] at cost;omega
end NLARootBatch.MomentGeometry
end
