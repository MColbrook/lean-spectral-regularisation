module


public import SpectralRegularisation.Implementation.RootAssemblyGridBuiltShiftWork
public import SpectralRegularisation.Implementation.RootAssemblyGridPrepareWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyGridBuild
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
open scoped BigOperators

def reportShift : Program := [.mul 8 40 8 1,.mul 13 40 13 2,.halt]
def registerShift := sequenceProgram (sequenceProgram prepare buildThenGrid) reportShift

/-- Input register 150100 is the returned child packet and register 31 is the
parent frontier. Register 40 (natural bank) holds the retained eigenvalues;
42 holds their dimensionless grid radii. The returned shift is written as two
real scalar words at registers 8 and 13. -/
theorem parent_shift {p ell n : ℕ} (s : MachineState) (hn : p+ell=n) (he : 0<ell)
    (nword : s.indices 0=n) (ellword : s.indices 114013=ell)
    (vBefore : s.indices 40+2*p≤s.indices 31)
    (uBefore : s.indices 150100+2*(ell*ell)+2*ell≤s.indices 31)
    (rBefore : s.indices 42+p≤s.indices 31)
    (v : Fin p→ℂ) (childEigen : Fin ell→ℂ) (σ τ : Fin p→ℝ) (t δ : ℝ)
    (δword : s.registers 90000=δ) (hδ : 0<δ) (hσ : ∀ i,0≤σ i) (hτ : ∀ i,σ i≤τ i ∧ τ i≤2*σ i)
    (ht : Real.sqrt ell≤t) (ht' : t≤2*Real.sqrt ell) (mass : (∑ i,σ i^2)≤64)
    (V : ∀ i,v i=readComplex s.memory (s.indices 40) i)
    (U : ∀ j,childEigen j=readComplex s.memory (s.indices 150100+2*(ell*ell)) j)
    (RR : ∀ i : Fin p,s.memory (s.indices 42+i)=max 1 (2*n*τ i/t)) :
    ∃ steps f,execute registerShift steps {s with pc:=0}=some f ∧ Halted registerShift f ∧
      steps ≤ 19575*(n+1)^3 ∧
      (∀ j,j<s.indices 31 ∨ s.indices 31+5*(p*ell)≤j → f.memory j=s.memory j) ∧
      (∀ j,73≤j → f.indices j=s.indices j ∧ f.registers j=s.registers j) ∧
      let z : ℂ:=⟨f.registers 8,f.registers 13⟩
      ‖z‖<δ/1024 ∧ ∀ i j,δ/1048576*max (1/(n:ℝ)) (σ i/Real.sqrt ell)≤‖v i-(2*childEigen j+z)‖ := by
  obtain ⟨g,eg,hg,h⟩:=prepare_run s (by omega)
  have size : g.indices 47=p*ell:=by rw [h.size,nword,ellword,show n-ell=p by omega]
  have base : g.indices 43=s.indices 31:=h.base
  have ce : g.indices 41=s.indices 150100+2*(ell*ell):=by rw [h.childValues,ellword]
  have scale : g.registers 40=δ/(1048576*n):=by rw [h.gamma,nword,δword]
  obtain ⟨w,b,eb,hb,cb,out⟩:=built_shift g hn he (h.ell.trans ellword) size (h.gridSize.trans size)
    (by rw [h.gridSide,nword]) h.gridBase h.k0 h.i0 h.j0 (by rw [base,h.vbase];exact vBefore)
    (by rw [base,ce];exact uBefore) (by rw [base,h.rbase];exact rBefore) v childEigen σ τ t δ
    hδ hσ hτ ht ht' mass scale (by simpa only [h.mem,h.vbase] using V)
    (by simpa only [h.mem,ce] using U) (by simpa only [h.mem,h.rbase] using RR)
  obtain ⟨a,c,va,vc,_,_,gap⟩:=out.result
  have e1:=execute_sequence prepare buildThenGrid {s with pc:=0} g b 20 w eg hg eb
  have h1:=halted_sequence prepare buildThenGrid b hb
  let f:={b with pc:=2,registers:=Function.update (Function.update b.registers 8 (b.registers 40*b.registers 8)) 13 (b.registers 40*b.registers 13)}
  have ex : execute reportShift 2 {b with pc:=0}=some f:=rfl
  have halt : Halted reportShift f:=rfl
  have all:=execute_sequence (sequenceProgram prepare buildThenGrid) reportShift {s with pc:=0} _ f (20+1+w) 2 e1 h1 ex
  have endH:=halted_sequence (sequenceProgram prepare buildThenGrid) reportShift f halt
  refine ⟨_,_,all,endH,?_,?_,?_,?_⟩
  · nlinarith only [cb,Nat.zero_le n,Nat.zero_le (n*n),Nat.zero_le (n*n*n)]
  · intro j hj
    exact (out.frame j (by simpa only [base] using hj)).trans (congrFun h.mem j)
  · intro j hj
    have rr : f.registers j=b.registers j:=by simp [f,show j≠13 by omega,show j≠8 by omega]
    exact ⟨((out.high j hj).1).trans ((h.frame j hj).1),rr.trans (((out.high j hj).2).trans ((h.frame j hj).2))⟩
  · simpa only [relocateState,f,Function.update_of_ne (by decide : (8:ℕ)≠13),Function.update_self,out.scale,scale,va,vc] using gap

end NLARootAssemblyGridBuild
end
