module


public import SpectralRegularisation.Implementation.RootAssemblyGridCompactLoopWork
public import SpectralRegularisation.Implementation.RootAssemblyGridComputedShiftWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyGridCompact
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootAssemblyGridRadius NLARootAssemblyRetainedLabels

def retainedLabels (s : MachineState) := embed (score s) ((s.registers 114001)^2) (s.indices 0)
def stoppedShift := sequenceProgram compact computedShift

/-- The scan uses the actual squared cutoff and copies precisely the
retained eigenvalues. All shift parameters and all table entries are
computed from the ordinary stopped-parent packet and the child return. -/
theorem stopped_shift (s : MachineState) (hn : 2≤s.indices 0) (he : 0<s.indices 114013)
    (dimension : (kept s (s.indices 0)).length+s.indices 114013=s.indices 0)
    (δpos : 0<s.registers 90000)
    (oldBefore : s.indices 120004+2*s.indices 0≤s.indices 31)
    (scoreBefore : s.indices 114011+2*s.indices 0≤s.indices 31)
    (childBefore : s.indices 150100+2*(s.indices 114013*s.indices 114013)+2*s.indices 114013≤s.indices 31)
    (inj : Function.Injective (fun j : Fin (s.indices 0)=>oldValue s j))
    (bound : ∀ j : Fin (s.indices 0),‖oldValue s j‖≤2) :
    let n:=s.indices 0
    let ell:=s.indices 114013
    let p:=(kept s n).length
    let δ:=s.registers 90000
    let e:=retainedLabels s
    ∃ steps f,execute stoppedShift steps {s with pc:=0}=some f ∧ Halted stoppedShift f ∧
      steps ≤ 19700*(n+1)^3 ∧
      (∀ j,j<s.indices 31 ∨ s.indices 31+2*n+p+5*(p*ell)≤j → f.memory j=s.memory j) ∧
      (∀ j,111≤j → f.indices j=s.indices j ∧ f.registers j=s.registers j) ∧
      let z : ℂ:=⟨f.registers 8,f.registers 13⟩
      ‖z‖<δ/1024 ∧ ∀ (i : Fin p) (j : Fin ell),
        δ/1048576*max (1/(n:ℝ)) (NLASpectralBounds.nearestGap (fun a : Fin n=>oldValue s a) (e i)/Real.sqrt ell)
          ≤ ‖oldValue s (e i)-(2*childValue s ell j+z)‖ := by
  intro n ell p δ e
  obtain ⟨u,g,eg,hg,cu,V,base,ix,reg,packed⟩:=compact_run s oldBefore scoreBefore
  have nword : g.indices 0=n:=ix 0 (by decide) (by decide) (by decide)
  have eword : g.indices 114013=ell:=ix 114013 (by decide) (by decide) (by decide)
  have oldPtr:=ix 120004 (by decide) (by decide) (by decide)
  have childPtr:=ix 150100 (by decide) (by decide) (by decide)
  have read (a k : ℕ) (h : a+2*k+1<s.indices 31) : readComplex g.memory a k=readComplex s.memory a k := by
    simp only [readComplex,packed.frame _ (Or.inl (show a+2*k<s.indices 31 by omega)),packed.frame _ (Or.inl h)]
  have same (j : Fin n) : oldValue g j=oldValue s j := by
    unfold oldValue;rw [oldPtr,read _ _ (by have hi:=j.isLt;dsimp [n] at hi;omega)]
  have vals : (fun j : Fin n=>oldValue g j)=(fun j : Fin n=>oldValue s j) := funext same
  have child (j : Fin ell) : childValue g ell j=childValue s ell j:=by
    unfold childValue;rw [childPtr,read _ _ (by have hi:=j.isLt;dsimp [ell] at *;omega)]
  have keep (i : Fin p) : valueAt g i=oldValue g (e i) := by
    unfold valueAt;rw [V,same]
    exact packed.data i i.isLt
  have inject : Function.Injective (fun j : Fin n=>oldValue g j):=vals ▸ inj
  have bounds (j : Fin n) : ‖oldValue g j‖≤2:=by rw [same];exact bound j
  have ple : p≤n:=by dsimp [p,n] at *;omega
  obtain ⟨w,f,ef,hf,cw,m,high,result⟩:=computed_shift (n:=n) (p:=p) (ell:=ell) g dimension hn he nword eword δ (reg 90000 (by decide)) δpos
    (by rw [V,base];change s.indices 31+2*p≤s.indices 31+2*n;omega)
    (by rw [oldPtr,base];omega) (by rw [childPtr,base];exact childBefore.trans (Nat.le_add_right _ _)) e keep inject bounds
  have both:=execute_sequence compact computedShift {s with pc:=0} g f u w eg hg ef
  refine ⟨_,_,both,halted_sequence _ _ _ hf,?_,?_,?_,?_⟩
  · change u+1+w≤19700*(n+1)^3
    change u≤15*n+15 at cu
    nlinarith only [cu,cw,Nat.zero_le n,Nat.zero_le (n*n),Nat.zero_le (n*n*n)]
  · intro j hj
    exact (m j (by rw [show g.indices 31=s.indices 31+2*n from base];omega)).trans (packed.frame j (by change j<s.indices 31 ∨ s.indices 31+2*p≤j;omega))
  · intro j hj
    exact ⟨((high j (by omega)).1).trans (ix j (by omega) (by omega) (by omega)),((high j (by omega)).2).trans (reg j (by omega))⟩
  · refine ⟨result.1,?_⟩
    intro i j
    have ev:=result.2 i j
    rw [vals] at ev
    let shift : ℂ:=⟨f.registers 8,f.registers 13⟩
    have d : oldValue g (e i)-(2*childValue g ell j+shift)=oldValue s (e i)-(2*childValue s ell j+shift):=
      congrArg₂ (fun x y : ℂ=>x-(2*y+shift)) (same (e i)) (child j)
    exact ev.trans_eq (congrArg (fun z : ℂ=>‖z‖) d)

end NLARootAssemblyGridCompact
end
