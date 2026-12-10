module


public import SpectralRegularisation.Implementation.RootAssemblyParentGeometryWork
public import SpectralRegularisation.Implementation.RootAssemblyParentMeasuredCutWork
public import SpectralRegularisation.Implementation.RootAssemblyGridShiftedBlockWork

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootAssemblyGridOrigin
open Matrix DeterministicSpectralRegularisation NLARootLiteralFirstSelection NLARootLocalStagePotential
 NLARootAssemblyFirstStop NLARootAssemblyChildReceiver NLARootAssemblyPrivateReturn
 NLAMatrixMemoryRefinement NLARootAssemblyRetainedCoordinates NLARootAssemblyBasisProjectors
open scoped Matrix.Norms.L2Operator BigOperators

/-- All four quantities are explicit block formulas evaluated on the parent,
the returned child packet and the computed complex shift. -/
def AssemblyValues {n m : ℕ} (hm : m≤n) (A : CMatrix n) (δ : ℝ) (s par : MachineState)
    (e : Fin m ↪ Fin n) (o : Output (n-m)) (z : ℂ) (L : ℕ) (Mc : ℝ) : Prop :=
  let q:=cut hm
  let rot:=fun M:CMatrix n=>M.submatrix q q
  let S:=readMatrix par.memory (par.indices 91063) n
  let J:=readMatrix par.memory (par.indices 91064) n
  let T:=rot (readMatrix par.memory (par.indices 91065) n)
  let Y:=J*matrix n s 120002
  let Z:=matrix n s 120003*S
  let X:CMatrix m:=fun a i=>Y (q (.inl a)) (e i)
  let W:CMatrix m:=fun i a=>Z (e i) (q (.inl a))
  let v:=nodes n s ∘ e
  let w:=fun j=>2*o.eigenvalues j+z
  let K:=W*T.toBlocks₁₂*o.eigenbasis
  let D:Matrix (Fin m) (Fin (n-m)) ℂ:=fun i j=>K i j/(w j-v i)
  let Y':=rot S*fromBlocks X (X*D) 0 o.eigenbasis
  let Z':=fromBlocks W (-(D*o.inverseEigenbasis)) 0 o.inverseEigenbasis*rot J
  let M:=rot S*fromBlocks T.toBlocks₁₁ T.toBlocks₁₂ 0 (newBlock n m par o z)*rot J
  let vals:=Sum.elim v w
  let Q:=max 1 (s.registers 114001)
  ‖M-rot A‖<δ ∧ Y'*Z'=1 ∧ Z'*Y'=1 ∧ M=Y'*diagonal vals*Z' ∧ Function.Injective vals ∧
  (∀ i k,i≠k → 1/‖vals i-vals k‖≤max Q (max (Mc/2) (1048576*n/δ))) ∧
  (∑ k,‖P Y' Z' k‖)≤262144*Q*Real.sqrt ((n:ℝ)*L)*∑ j,‖P o.eigenbasis o.inverseEigenbasis j‖

theorem assemble_measured {n m : ℕ} {A : CMatrix n} {δ : ℝ} {seed : Program} {p : Parameters}
    {s par : MachineState} (res : NLARootLiteralFirstSelection.Result n A δ seed p s)
    (hn : 2≤n) (hm : m≤n) (he : 0<n-m) (hd : 0<δ) (hu : δ<1/2)
    (data : ParentData n m s par) (o : Output (n-m)) (child : Eigensystem (childMatrix n m par) (δ/64) o)
    (z : ℂ) (small : ‖z‖<δ/1024) (shift : ∀ i:Fin n,scoreWord s i≤(s.registers 114001)^2 →
      ∀ j:Fin (n-m),δ/1048576*max (1/(n:ℝ)) (NLASpectralBounds.nearestGap (nodes n s) i/Real.sqrt (n-m:ℕ))
        ≤‖nodes n s i-(2*o.eigenvalues j+z)‖) :
    ∃ e:Fin m ↪ Fin n, StrictMono e ∧
      (∀ k:Fin n,(∃ i,e i=k) ↔ scoreWord s k≤(s.registers 114001)^2) ∧
      ∀ (L:ℕ) (Mc:ℝ),64*(n:ℝ)≤δ*2^L → L+17≤3*L →
        (∀ i j,i≠j → 1≤Mc*‖o.eigenvalues i-o.eigenvalues j‖) → AssemblyValues hm A δ s par e o z L Mc := by
  obtain ⟨e,mono,cutoff,ts,js,sj,cond,yz,zy,factor,hH,zero,cols⟩:=data
  refine ⟨e,mono,cutoff,?_⟩
  intro L Mc lg ll mu
  let q:=cut hm
  let rot:=fun M:CMatrix n=>M.submatrix q q
  let S:=readMatrix par.memory (par.indices 91063) n
  let J:=readMatrix par.memory (par.indices 91064) n
  let T:=readMatrix par.memory (par.indices 91065) n
  let B:=matrix n s 120001
  let Y:=J*matrix n s 120002
  let Z:=matrix n s 120003*S
  let H:=trailingBlock n m par
  let G:=(rot T).toBlocks₁₁
  let C:=(rot T).toBlocks₁₂
  let X:CMatrix m:=fun a i=>Y (q (.inl a)) (e i)
  let W:CMatrix m:=fun i a=>Z (e i) (q (.inl a))
  let R:Fin m→Matrix (Fin m) (Fin (n-m)) ℂ:=fun i a b=>X a i*Z (e i) (q (.inr b))
  let σ:=fun i:Fin m=>Real.sqrt (gapWord s (e i))
  let Q:=max 1 (s.registers 114001)
  have old : ‖B-A‖<δ/3:=res.reference.error.trans (by linarith)
  obtain ⟨blocks,rsj,rjs,rc,rerr⟩:=cut_geometry hm A B T S J δ ts js sj cond old zero
  have Hcap:‖H‖≤1.02*(1+δ/3):=by simpa only [H,trailingBlock,res.saved_delta] using hH
  obtain ⟨wx,xw,g,pr⟩:=stored_coordinates hm e (nodes n s) T Y Z (fun i a h=>(cols i).1 a h) zy factor
  have eligible (i:Fin m):scoreWord s (e i)≤(s.registers 114001)^2:=(cutoff _).mp ⟨i,rfl⟩
  obtain ⟨q1,eqgap,v2,spos,sfour,spair,qs⟩:=measured_cut res hn e eligible
  let Ch:=childMatrix n m par+o.perturbation
  have chsmall : ‖Ch-(1/2:ℂ) • H‖<δ/64:=by
    change ‖childMatrix n m par+o.perturbation-childMatrix n m par‖<_
    rw [add_sub_cancel_left];linarith only [child.perturbation,hd]
  have sep (i:Fin m) (j:Fin (n-m)) :
      δ/1048576*max (1/(n:ℝ)) (σ i/Real.sqrt (n-m:ℕ))≤‖nodes n s (e i)-(2*o.eigenvalues j+z)‖:=by
    change δ/1048576*max _ (Real.sqrt (gapWord s (e i))/_)≤_
    have eq:Real.sqrt (gapWord s (e i))=NLASpectralBounds.nearestGap (nodes n s) (e i):=eqgap i
    rw [eq]
    exact shift _ (eligible i) j
  have act (i:Fin m):fromBlocks (P X W i) (R i) 0 (0:CMatrix (n-m))*fromBlocks G C 0 H
      =nodes n s (e i) • fromBlocks (P X W i) (R i) 0 0:=by
    have h₁:rot (basisProjector Y Z (e i))=fromBlocks (P X W i) (R i) 0 0:=(pr i).1
    have h₂:rot T=fromBlocks G C 0 H:=blocks
    rw [←h₁,←h₂]
    exact (pr i).2
  have cap (i:Fin m):‖fromBlocks (P X W i) (R i) 0 (0:CMatrix (n-m))‖≤1.02*Q*σ i:=by
    rw [←(pr i).1,norm_reindex]
    exact (cols i).2.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) (spos i))
  exact NLARootAssemblyStage.evaluated_stage (by omega : m+(n-m)=n) he
    (nodes n s ∘ e) o.eigenvalues (rot A) (rot S) (rot J) G X W H Ch o.eigenbasis o.inverseEigenbasis
    C R σ z δ Q Mc hd hu q1 lg ll rsj rjs rc rerr Hcap g xw wx chsmall child.factorization
    child.rightInverse child.leftInverse mu v2 spos sfour spair qs small sep act cap

end NLARootAssemblyGridOrigin
end
