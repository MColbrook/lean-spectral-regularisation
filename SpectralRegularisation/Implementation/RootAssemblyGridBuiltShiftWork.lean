module


public import SpectralRegularisation.Implementation.RootAssemblyGridTableWork
public import SpectralRegularisation.Implementation.RootAssemblyGridAdaptiveExecutionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyGridBuild
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootAssemblyGridSelect
open scoped BigOperators

def buildThenGrid := sequenceProgram tableProgram gridProgram

structure ShiftResult {p ell n : ℕ} (s f : MachineState) (v : Fin p→ℂ) (childEigen : Fin ell→ℂ)
    (σ : Fin p→ℝ) (δ : ℝ) : Prop where
  frame : ∀ j,j<s.indices 43 ∨ s.indices 43+5*(p*ell)≤j → f.memory j=s.memory j
  high : ∀ j,73≤j → f.indices j=s.indices j ∧ f.registers j=s.registers j
  scale : f.registers 40=s.registers 40
  result : ∃ a b : ℤ,f.registers 8=(a:ℝ) ∧ f.registers 13=(b:ℝ) ∧
    |a|≤(256:ℤ)*n ∧ |b|≤(256:ℤ)*n ∧
    let γ:=δ/(1048576*n)
    let z : ℂ:=⟨γ*a,γ*b⟩
    ‖z‖<δ/1024 ∧ ∀ i j,δ/1048576*max (1/(n:ℝ)) (σ i/Real.sqrt ell)≤‖v i-(2*childEigen j+z)‖

theorem built_shift {p ell n : ℕ} (s : MachineState) (hn : p+ell=n) (he : 0<ell)
    (e : s.indices 45=ell) (sizeB : s.indices 47=p*ell) (sizeG : s.indices 11=p*ell)
    (qword : s.indices 17=256*n) (base : s.indices 16=s.indices 43)
    (k0 : s.indices 48=0) (i0 : s.indices 49=0) (j0 : s.indices 50=0)
    (vBefore : s.indices 40+2*p≤s.indices 43) (uBefore : s.indices 41+2*ell≤s.indices 43)
    (rBefore : s.indices 42+p≤s.indices 43)
    (v : Fin p→ℂ) (childEigen : Fin ell→ℂ) (σ τ : Fin p→ℝ) (t δ : ℝ)
    (hδ : 0<δ) (hσ : ∀ i,0≤σ i) (hτ : ∀ i,σ i≤τ i ∧ τ i≤2*σ i)
    (ht : Real.sqrt ell≤t) (ht' : t≤2*Real.sqrt ell) (mass : (∑ i,σ i^2)≤64)
    (scale : s.registers 40=δ/(1048576*n))
    (V : ∀ i,v i=readComplex s.memory (s.indices 40) i)
    (U : ∀ j,childEigen j=readComplex s.memory (s.indices 41) j)
    (RR : ∀ i : Fin p,s.memory (s.indices 42+i)=max 1 (2*n*τ i/t)) :
    ∃ steps f,execute buildThenGrid steps {s with pc:=0}=some f ∧ Halted buildThenGrid f ∧
      steps ≤ 19550*(n+1)^3 ∧ ShiftResult (n:=n) s f v childEigen σ δ := by
  have npos : (0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
  have nz : s.registers 40≠0:=by rw [scale];positivity
  obtain ⟨u,h,eh,hh,cu,hb⟩:=table_run s p ell he nz e sizeB k0 i0 j0 vBefore uBefore rBefore
  have nq : h.indices 17=256*n:=(hb.ix 17 (by decide)).trans qword
  have ns : h.indices 11=p*ell:=(hb.ix 11 (by decide)).trans sizeG
  have nb : h.indices 16=s.indices 43:=(hb.ix 16 (by decide)).trans base
  have adr (i : Fin p) (j : Fin ell) : (addressEquiv ns (i,j)).val/ell=i.val ∧ (addressEquiv ns (i,j)).val%ell=j.val := by
    apply coordinates j.isLt
    change i.val*ell+j.val=j.val+ell*i.val;ac_rfl
  have cX (i : Fin p) (j : Fin ell) : pairCenter s ell (addressEquiv ns (i,j)) 0=
      ((v i).re-(2*childEigen j).re)/(δ/(1048576*n)) := by
    simp [pairCenter,(adr i j).1,(adr i j).2,V,U,readComplex,scale,two_mul]
  have cY (i : Fin p) (j : Fin ell) : pairCenter s ell (addressEquiv ns (i,j)) 1=
      ((v i).im-(2*childEigen j).im)/(δ/(1048576*n)) := by
    simp [pairCenter,(adr i j).1,(adr i j).2,V,U,readComplex,scale,two_mul]
  have rr (i : Fin p) (j : Fin ell) : pairRadius s ell (addressEquiv ns (i,j))=max 1 (2*n*τ i/t) := by
    simp only [pairRadius,(adr i j).1];exact RR i
  obtain ⟨w,f,ef,hf,cw,m,high,a,b,va,vb,ha,hb',gap⟩:=adaptive_run hn he h ns nq v (fun j=>2*childEigen j)
    σ τ t δ hδ hσ hτ ht ht' mass (fun k=>pairCenter s ell k 0) (fun k=>pairCenter s ell k 1)
    (pairRadius s ell) (by rw [nb,ns];exact hb.fill.table) cX cY rr
  have both:=execute_sequence tableProgram gridProgram {s with pc:=0} h f u w eh hh ef
  refine ⟨_,_,both,halted_sequence _ _ _ hf,?_,?_,?_,((high 40 (by decide)).2).trans (hb.real 40 (by decide)),a,b,va,vb,ha,hb',gap⟩
  · have prod : p*ell ≤ n*n:=Nat.mul_le_mul (by omega) (by omega)
    have bound:=Nat.mul_le_mul_right 48 prod
    nlinarith only [cu,cw,bound,Nat.zero_le n,Nat.zero_le (n*n),Nat.zero_le (n*n*n)]
  · intro j hj;exact (congrFun m j).trans (hb.fill.frame j hj)
  · intro j hj
    exact ⟨((high j (by omega)).1).trans (hb.ix j (Or.inr hj)),((high j (by omega)).2).trans (hb.real j (by omega))⟩

end NLARootAssemblyGridBuild
end
