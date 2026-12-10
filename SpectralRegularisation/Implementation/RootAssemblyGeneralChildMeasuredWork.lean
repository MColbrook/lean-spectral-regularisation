module

public import SpectralRegularisation.Implementation.RootAssemblyObservedMeasuredCutWork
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
open scoped Matrix.Norms.L2Operator BigOperators

/-- Required child output at the exact recursive tolerance. In particular
the current terminal perturbation may consume up to one third of that tolerance. -/
structure ChildOutput {d:ℕ} (X:CMatrix d) (δ:ℝ) (o:Output d):Prop where
  perturbation:‖o.perturbation‖<δ
  simple:Function.Injective o.eigenvalues
  rightInverse:o.eigenbasis*o.inverseEigenbasis=1
  leftInverse:o.inverseEigenbasis*o.eigenbasis=1
  factorization:X+o.perturbation=o.eigenbasis*diagonal o.eigenvalues*o.inverseEigenbasis

theorem child_output_of_correct {d:ℕ} {X:CMatrix d} {δ C:ℝ} {o:Output d} (h:CorrectOutput X δ C o):
    ChildOutput X δ o:=⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩

theorem general_child_pair_bound {d:ℕ} (X:CMatrix d) (δ:ℝ) (o:Output d) (child:ChildOutput X δ o):
    ∀ i j:Fin d,i≠j → 1≤(1/spectralGap (X+o.perturbation))*‖o.eigenvalues i-o.eigenvalues j‖:=by
  intro i j ne
  have hd:2≤d:=by
    by_contra! h
    apply ne;apply Fin.ext
    have:=i.isLt;have:=j.isLt;omega
  obtain ⟨pos,_,lower⟩:=spectralGap_is_positive_minimum hd (X+o.perturbation) o.eigenbasis
    o.inverseEigenbasis o.eigenvalues child.leftInverse child.factorization child.simple
  rw [one_div,←div_eq_inv_mul]
  exact (le_div_iff₀ pos).mpr (by simpa using lower i j ne)

/-- Assemble from the actual current stopped-reference ledger at either accelerated depth. -/
theorem assemble_general_child {p:Parameters} {A base:CMatrix p.n} {j scanTime m:ℕ} {b r s par:MachineState}
    (h:RoundObservation p A base j b r s) (ctl:RoundControls p b)
    (scan:execute secondSelector scanTime {b with pc:=0}=some s) (halt:Halted secondSelector s)
    (acc:accelerated p) (flag:s.indices 114016=0)
    (hm : m≤p.n) (he : 0<p.n-m) 
    (data : ParentData p.n m s par) (o : Output (p.n-m)) (child : ChildOutput (childMatrix p.n m par) (p.delta/64) o)
    (z : ℂ) (small : ‖z‖<p.delta/1024) (shift : ∀ i:Fin p.n,scoreWord s i≤(s.registers 114001)^2 →
      ∀ j:Fin (p.n-m),p.delta/1048576*max (1/(p.n:ℝ)) (NLASpectralBounds.nearestGap (nodes p.n s) i/Real.sqrt (p.n-m:ℕ))
        ≤‖nodes p.n s i-(2*o.eigenvalues j+z)‖) :
    ∃ e:Fin m ↪ Fin p.n, StrictMono e ∧
      (∀ k:Fin p.n,(∃ i,e i=k) ↔ scoreWord s k≤(s.registers 114001)^2) ∧
      ∀ (L:ℕ) (Mc:ℝ),64*(p.n:ℝ)≤p.delta*2^L → L+17≤3*L →
        (∀ i j,i≠j → 1≤Mc*‖o.eigenvalues i-o.eigenvalues j‖) → AssemblyValues hm A p.delta s par e o z L Mc := by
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
  let σ:=fun i:Fin m=>Real.sqrt (gapWord s (e i))
  let Q:=max 1 (s.registers 114001)
  have old : ‖B-A‖<p.delta/3:=(current_assembly_matrix h).2.1
  have saved:=(rescan_parameter_words ctl scan).1
  have hd:=p.delta_positive
  have hu:=p.delta_half
  obtain ⟨blocks,rsj,rjs,rc,rerr⟩:=cut_geometry hm A B T S J p.delta ts js sj cond old zero
  have Hcap:‖H‖≤1.02*(1+p.delta/3):=by simpa only [H,trailingBlock,saved] using hH
  obtain ⟨wx,xw,g,pr⟩:=stored_coordinates hm e (nodes p.n s) T Y Z (fun i a h=>(cols i).1 a h) zy factor
  have eligible (i:Fin m):scoreWord s (e i)≤(s.registers 114001)^2:=(cutoff _).mp ⟨i,rfl⟩
  obtain ⟨q1,eqgap,v2,spos,sfour,spair,qs⟩:=current_measured_cut h scan halt acc flag e eligible
  let Ch:=childMatrix p.n m par+o.perturbation
  have chsmall : ‖Ch-(1/2:ℂ) • H‖<p.delta/64:=by
    change ‖childMatrix p.n m par+o.perturbation-childMatrix p.n m par‖<_
    rw [add_sub_cancel_left];exact child.perturbation
  have sep (i:Fin m) (j:Fin (p.n-m)) :
      p.delta/1048576*max (1/(p.n:ℝ)) (σ i/Real.sqrt (p.n-m:ℕ))≤‖nodes p.n s (e i)-(2*o.eigenvalues j+z)‖:=by
    change p.delta/1048576*max _ (Real.sqrt (gapWord s (e i))/_)≤_
    have eq:Real.sqrt (gapWord s (e i))=NLASpectralBounds.nearestGap (nodes p.n s) (e i):=eqgap i
    rw [eq]
    exact shift _ (eligible i) j
  have act (i:Fin m):fromBlocks (P X W i) (R i) 0 (0:CMatrix (p.n-m))*fromBlocks G C 0 H
      =nodes p.n s (e i) • fromBlocks (P X W i) (R i) 0 0:=by
    have h₁:rot (basisProjector Y Z (e i))=fromBlocks (P X W i) (R i) 0 0:=(pr i).1
    have h₂:rot T=fromBlocks G C 0 H:=blocks
    rw [←h₁,←h₂]
    exact (pr i).2
  have cap (i:Fin m):‖fromBlocks (P X W i) (R i) 0 (0:CMatrix (p.n-m))‖≤1.02*Q*σ i:=by
    rw [←(pr i).1,norm_reindex]
    exact (cols i).2.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) (spos i))
  exact NLARootAssemblyStage.evaluated_stage (by omega : m+(p.n-m)=p.n) he
    (nodes p.n s ∘ e) o.eigenvalues (rot A) (rot S) (rot J) G X W H Ch o.eigenbasis o.inverseEigenbasis
    C R σ z p.delta Q Mc hd hu q1 lg ll rsj rjs rc rerr Hcap g xw wx chsmall child.factorization
    child.rightInverse child.leftInverse mu v2 spos sfour spair qs small sep act cap


theorem general_child_measured_output {p:Parameters} {A base:CMatrix p.n} {j scanTime m:ℕ} {b r s par:MachineState}
    (h:RoundObservation p A base j b r s) (ctl:RoundControls p b) (scan:execute secondSelector scanTime {b with pc:=0}=some s)
    (halt:Halted secondSelector s) (acc:accelerated p) (flag:s.indices 114016=0)
    (hm:m≤p.n) (pos:0<p.n-m) (data:ParentData p.n m s par) (o:Output (p.n-m))
    (child:ChildOutput (childMatrix p.n m par) (p.delta/64) o) (z:ℂ) (small:‖z‖<p.delta/1024)
    (shift:∀ i:Fin p.n,scoreWord s i≤(s.registers 114001)^2 → ∀ k:Fin (p.n-m),
      p.delta/1048576*max (1/(p.n:ℝ)) (NLASpectralBounds.nearestGap (nodes p.n s) i/Real.sqrt (p.n-m:ℕ))
        ≤‖nodes p.n s i-(2*o.eigenvalues k+z)‖):
    ∃ e:Fin m ↪ Fin p.n,StrictMono e ∧ (∀ k:Fin p.n,(∃ i,e i=k) ↔ scoreWord s k≤(s.registers 114001)^2) ∧
      MeasuredOutput hm A p.delta s par e o z ∧ MeasuredFactors hm A p.delta s par e o z :=by
  obtain ⟨e,mono,cut,stage⟩:=assemble_general_child h ctl scan halt acc flag hm pos data o child z small shift
  obtain ⟨cov,rng,hq⟩:=current_stored_budgets h ctl scan acc flag
  have raw:=stage _ _ cov rng (general_child_pair_bound _ _ _ child)
  have actual:ActualAssembly hm A p.delta s par e o z:=by
    simpa only [AssemblyValues,ActualAssembly,max_eq_right hq] using raw
  exact ⟨e,mono,cut,flatten_actual hm p.order A p.delta s par e o z actual,measured_factors hm A p.delta s par e o z actual⟩
end NLARootIndividualReference
end
