module

public import SpectralRegularisation.Implementation.RootAssemblyGeneralChildMeasuredWork
public import SpectralRegularisation.Implementation.RootAssemblyFrozenMeasuredCutWork
public import SpectralRegularisation.Implementation.RootAssemblyFrozenRecursivePacketWork
public import SpectralRegularisation.Implementation.RootAssemblyObservedMeasuredAssemblyWork
public import SpectralRegularisation.Implementation.RootAssemblyParentEvaluatedWork
public import SpectralRegularisation.Implementation.RootAssemblyParentBudgetsWork
public import SpectralRegularisation.Implementation.RootAssemblySeparatedConditionBoundsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLARootTerminalContinuation NLARootAssemblyGridOrigin NLARootLiteralFirstSelection NLARootAssemblyFirstStop
  NLARootAssemblyChildReceiver NLARootAssemblyPrivateReturn NLAMatrixMemoryRefinement
  NLARootAssemblyRetainedCoordinates NLARootAssemblyBasisProjectors
open NLARootReferenceContinuation
open scoped Matrix.Norms.L2Operator BigOperators
/-- This is a mathematical parameter substitution in the existing assembly
inequalities. The matrix, eigenvalue, and output readers refer to the actual
machine words. The inequality uses the corrected cap Q and the true level. -/
def frozenBudgetView (p:Parameters) (s:MachineState):MachineState :=
  {s with registers:=fun k=>if k=114001 then Q p else s.registers k,
          indices:=fun k=>if k=91010 then p.L else s.indices k}

/-- Apply the checked triangular assembly estimate to the original frozen
labels and their true updated gaps. -/
theorem assemble_frozen {p:Parameters} {A:CMatrix p.n} {m:ℕ} {s par:MachineState} {scores:Fin p.n→ℝ} {flags:Finset (Fin p.n)}
    (I:FrozenInstalled p A scores flags s) (normA:‖A‖≤1) (hm:m≤p.n) (he:0<p.n-m)
    (data:FrozenParentData p flags m s par) (o:Output (p.n-m)) (child:ChildOutput (childMatrix p.n m par) (p.delta/64) o)
    (z:ℂ) (small:‖z‖<p.delta/1024) (shift:∀ i:Fin p.n,i∉flags → ∀ j:Fin (p.n-m),
      p.delta/1048576*max (1/(p.n:ℝ)) (NLASpectralBounds.nearestGap (nodes p.n s) i/Real.sqrt (p.n-m:ℕ))
        ≤‖nodes p.n s i-(2*o.eigenvalues j+z)‖):
    ∃ e:Fin m ↪ Fin p.n,StrictMono e ∧ (∀ k:Fin p.n,(∃ i,e i=k) ↔ k∉flags) ∧
      ∀ (L:ℕ) (Mc:ℝ),64*(p.n:ℝ)≤p.delta*2^L → L+17≤3*L →
        (∀ i j,i≠j → 1≤Mc*‖o.eigenvalues i-o.eigenvalues j‖) →
         AssemblyValues hm A p.delta (frozenBudgetView p s) par e o z L Mc:=by
  obtain ⟨e,mono,cutoff,ts,js,sj,cond,yz,zy,factor,hH,zero,cols⟩:=data
  refine ⟨e,mono,cutoff,?_⟩
  intro L Mc lg ll mu
  let q:=cut hm
  let rot:=fun M:CMatrix p.n=>M.submatrix q q
  let S:=readMatrix par.memory (par.indices 91063) p.n
  let J:=readMatrix par.memory (par.indices 91064) p.n
  let T:=readMatrix par.memory (par.indices 91065) p.n
  let B:=matrix p.n s 120001
  let Y:=J*matrix p.n s 120002
  let Z:=matrix p.n s 120003*S
  let H:=trailingBlock p.n m par
  let G:=(rot T).toBlocks₁₁
  let C:=(rot T).toBlocks₁₂
  let X:CMatrix m:=fun a i=>Y (q (.inl a)) (e i)
  let W:CMatrix m:=fun i a=>Z (e i) (q (.inl a))
  let R:Fin m→Matrix (Fin m) (Fin (p.n-m)) ℂ:=fun i a b=>X a i*Z (e i) (q (.inr b))
  let σ:=fun i:Fin m=>NLASpectralBounds.nearestGap (nodes p.n s) (e i)
  let Q:=max 1 (NLARootLocalStagePotential.Q p)
  have old : ‖B-A‖<p.delta/3:=I.close
  have hd:=p.delta_positive
  have hu:=p.delta_half
  obtain ⟨blocks,rsj,rjs,rc,rerr⟩:=cut_geometry hm A B T S J p.delta ts js sj cond old zero
  have Hcap:‖H‖≤1.02*(1+p.delta/3):=hH
  obtain ⟨wx,xw,g,pr⟩:=stored_coordinates hm e (nodes p.n s) T Y Z (fun i a h=>(cols i).1 a h) zy factor
  have eligible (i:Fin m):e i∉flags:=(cutoff _).mp ⟨i,rfl⟩
  obtain ⟨hq,v2,spos,sfour,spair,baseQ⟩:=frozen_measured_cut I normA e eligible
  have q1:1≤Q:=le_max_left _ _
  have qs (i:Fin m):1≤Q*σ i:=(baseQ i).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (spos i))
  let Ch:=childMatrix p.n m par+o.perturbation
  have chsmall : ‖Ch-(1/2:ℂ) • H‖<p.delta/64:=by
    change ‖childMatrix p.n m par+o.perturbation-childMatrix p.n m par‖<_
    rw [add_sub_cancel_left];exact child.perturbation
  have sep (i:Fin m) (j:Fin (p.n-m)) :
      p.delta/1048576*max (1/(p.n:ℝ)) (σ i/Real.sqrt (p.n-m:ℕ))≤‖nodes p.n s (e i)-(2*o.eigenvalues j+z)‖:=by
    exact shift _ (eligible i) j
  have act (i:Fin m):fromBlocks (P X W i) (R i) 0 (0:CMatrix (p.n-m))*fromBlocks G C 0 H
      =nodes p.n s (e i) • fromBlocks (P X W i) (R i) 0 0:=by
    have h₁:rot (basisProjector Y Z (e i))=fromBlocks (P X W i) (R i) 0 0:=(pr i).1
    have h₂:rot T=fromBlocks G C 0 H:=blocks
    rw [←h₁,←h₂]
    exact (pr i).2
  have cap (i:Fin m):‖fromBlocks (P X W i) (R i) 0 (0:CMatrix (p.n-m))‖≤1.02*Q*σ i:=by
    rw [←(pr i).1,norm_reindex]
    exact (cols i).2.2.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) (spos i))
  exact NLARootAssemblyStage.evaluated_stage (by omega : m+(p.n-m)=p.n) he
    (nodes p.n s ∘ e) o.eigenvalues (rot A) (rot S) (rot J) G X W H Ch o.eigenbasis o.inverseEigenbasis
    C R σ z p.delta Q Mc hd hu q1 lg ll rsj rjs rc rerr Hcap g xw wx chsmall child.factorization
    child.rightInverse child.leftInverse mu v2 spos sfour spair qs small sep act cap

end NLARootIndividualReference
end
