module


public import SpectralRegularisation.Implementation.RootAssemblyGridCarriedWork
public import SpectralRegularisation.Implementation.RootAssemblyReturnedChildOutputWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyGridOrigin
open DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootLiteralFirstSelection
  NLARootAssemblyPrivateArena NLARootAssemblyPrivateReturn NLARootAssemblyGridCompact NLARootAssemblyGridRadius
  NLARootAssemblyRetainedLabels NLARootAssemblyRetainedCollection NLARootAssemblyFirstStop

theorem packet_eigen (base d : ℕ) (f : MachineState) (j : Fin d) :
    childValue (restored (viewpoint base f)) d j=(response 0 base d f).eigenvalues j := by
  apply Complex.ext <;> simp [childValue,restored,viewpoint,response,decodeOutput,readComplex,Nat.add_assoc,Nat.mul_assoc]

theorem valid_meaning {n : ℕ} (sel oldPhys f : MachineState) (base d : ℕ)
    (c : Carried n sel (viewpoint base oldPhys)) (order : d=sel.indices 114013)
    (span : sel.indices 120004+2*n≤sel.indices 31)
    (result : ValidShift (restored (viewpoint base oldPhys)) (viewpoint base f)) :
    let z : ℂ:=⟨f.registers (bank 0 8),f.registers (bank 0 13)⟩
    ‖z‖<sel.registers 90000/1024 ∧ ∀ (i : Fin n),scoreWord sel i≤(sel.registers 114001)^2 →
      ∀ j : Fin d,sel.registers 90000/1048576*
        max (1/(n:ℝ)) (NLASpectralBounds.nearestGap (nodes n sel) i/Real.sqrt d)≤
          ‖nodes n sel i-(2*(response 0 base d oldPhys).eigenvalues j+z)‖ := by
  let v:=viewpoint base oldPhys
  let s:=restored v
  have nword : s.indices 0=n := by simp [s,restored,c.saved,v]
  have eword : s.indices 114013=d := by simpa [s,restored,v] using c.bad.trans order.symm
  subst n
  clear order
  subst d
  intro z
  have beforeScores : sel.indices 114011+2*s.indices 0≤protectedEnd (s.indices 0) sel:=by
    unfold protectedEnd NLARootAssemblyRetainedCollection.destBase;omega
  have beforeOld : sel.indices 120004+2*s.indices 0≤protectedEnd (s.indices 0) sel:=by
    unfold protectedEnd NLARootAssemblyRetainedCollection.destBase;omega
  have ix : s.indices 120004=sel.indices 120004:=by simpa [s,restored,v] using c.nodes
  have iscore : s.indices 114011=sel.indices 114011:=by simpa [s,restored,v] using c.scores
  have oldEq (i : Fin (s.indices 0)) : oldValue s i=nodes (s.indices 0) sel i := by
    simp only [oldValue,readComplex,nodes,NLAPolynomialDegree.readComplex,ix]
    change Complex.mk (v.memory _) (v.memory _)=_
    rw [c.protectedMemory _ (show sel.indices 120004+2*i.val<protectedEnd (s.indices 0) sel by have hi:=i.isLt;omega),
      c.protectedMemory _ (show sel.indices 120004+2*i.val+1<protectedEnd (s.indices 0) sel by have hi:=i.isLt;omega)]
  have scoreEq (i : Fin (s.indices 0)) : NLARootAssemblyGridCompact.score s i=scoreWord sel i := by
    unfold NLARootAssemblyGridCompact.score scoreWord NLAPolynomialDegree.readComplex
    rw [iscore];exact c.protectedMemory _ (by have hi:=i.isLt;omega)
  have tol : s.registers 90000=sel.registers 90000:=c.tolerance
  have q : s.registers 114001=sel.registers 114001:=c.cutoff
  have nodeEq : (fun i : Fin (s.indices 0)=>oldValue s i)=nodes (s.indices 0) sel:=funext oldEq
  change ValidShift s (viewpoint base f) at result
  refine ⟨?_,?_⟩
  · have small:=result.1
    change ‖z‖<s.registers 90000/1024 at small
    simpa only [tol] using small
  · intro i cut j
    have eligible : NLARootAssemblyGridCompact.score s i≤(s.registers 114001)^2:=by rw [scoreEq,q];exact cut
    obtain ⟨a,ea⟩:=((embedding_spec (NLARootAssemblyGridCompact.score s) ((s.registers 114001)^2) (s.indices 0)).2 i).mpr ⟨i.isLt,eligible⟩
    have lab : retainedLabels s a=i:=ea
    have gap:=result.2 a j
    change s.registers 90000/1048576*max (1/(s.indices 0:ℝ))
      (NLASpectralBounds.nearestGap (fun k : Fin (s.indices 0)=>oldValue s k) (retainedLabels s a)/Real.sqrt (s.indices 114013))
      ≤‖oldValue s (retainedLabels s a)-(2*childValue s (s.indices 114013) j+z)‖ at gap
    rw [lab,nodeEq,tol] at gap
    have val := packet_eigen base (s.indices 114013) oldPhys j
    exact gap.trans_eq (congrArg (fun z':ℂ=>‖z'‖) (congrArg₂ (fun x y:ℂ=>x-(2*y+z)) (oldEq i) val))

end NLARootAssemblyGridOrigin
end
