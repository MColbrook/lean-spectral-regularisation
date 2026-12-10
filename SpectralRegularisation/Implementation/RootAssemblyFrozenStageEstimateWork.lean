module

public import SpectralRegularisation.Implementation.RootAssemblyFrozenAssemblyValuesWork
public import SpectralRegularisation.Implementation.RootAssemblyDecodedStageEstimateWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLARootLiteralFirstSelection NLARootAssemblyFirstStop NLARootAssemblyGridOrigin NLARootAssemblyChildReceiver
  NLARootAssemblyPrivateReturn NLARootReferenceContinuation NLARootAssemblyParameters
open scoped Matrix.Norms.L2Operator BigOperators

/-- The analytic frozen-stage accounting gives exactly the same quantitative
stage recurrence as other returns, on the genuine corrected parent matrix
and the actual child output. -/
theorem frozen_stage_estimate {p:Parameters} {A:CMatrix p.n} {s par:MachineState} {scores:Fin p.n→ℝ} {flags:Finset (Fin p.n)} {m:ℕ}
    (I:FrozenInstalled p A scores flags s) (normA:‖A‖≤1) (acc:accelerated p) (hm:m≤p.n) (pos:0<p.n-m)
    (sm:p.n-m<p.n) (zero:p.depth=0 → (p.n-m)^1000≤p.n^947) (one:p.depth=1 → (p.n-m)^50≤p.n^39)
    (data:FrozenParentData p flags m s par) (o:Output (p.n-m)) (child:ChildOutput (childMatrix p.n m par) (p.delta/64) o)
    (z:ℂ) (small:‖z‖<p.delta/1024) (shift:∀ i:Fin p.n,i∉flags → ∀ j:Fin (p.n-m),
      p.delta/1048576*max (1/(p.n:ℝ)) (NLASpectralBounds.nearestGap (nodes p.n s) i/Real.sqrt (p.n-m:ℕ))
        ≤‖nodes p.n s i-(2*o.eigenvalues j+z)‖):
    ∃ e:Fin m ↪ Fin p.n, StrictMono e ∧ (∀ k:Fin p.n,(∃ i,e i=k) ↔ k∉flags) ∧
      StageEstimate p A (assembledOutput hm A s par e o z) (childMatrix p.n m par) o:=by
  obtain ⟨e,mono,cut,stage⟩:=assemble_frozen I normA hm pos data o child z small shift
  let book:=frozenBudgetView p s
  have lev:book.indices 91010=p.L:=rfl
  have cap:book.registers 114001=Q p:=rfl
  have belong (i:Fin m):e i∉flags:=(cut _).mp ⟨i,rfl⟩
  have cut1:1≤book.registers 114001:=(frozen_measured_cut I normA e belong).1
  have hd:=p.delta_positive
  have hu:=p.delta_half
  have cover:64*(p.n:ℝ)≤p.delta*(2:ℝ)^p.L:=by simpa only [mul_comm p.delta] using (div_le_iff₀ hd).mp p.level_cover
  have nr:(2:ℝ)≤p.n:=by exact_mod_cast p.order
  have range:9≤p.L:=by
    by_contra! low
    have h:(2:ℝ)^p.L≤2^8:=pow_le_pow_right₀ (by norm_num) (by omega)
    have upper:=mul_le_mul_of_nonneg_left h hd.le
    norm_num at upper
    linarith only [upper,cover,nr,hu]
  have raw:=stage p.L _ cover (by omega) (general_child_pair_bound _ _ _ child)
  change AssemblyValues hm A p.delta book par e o z p.L _ at raw
  have actual:ActualAssembly hm A p.delta book par e o z:=by
    simpa only [AssemblyValues,ActualAssembly,max_eq_right cut1,lev] using raw
  have measured:=flatten_actual hm p.order A p.delta book par e o z actual
  obtain ⟨mass,pairs⟩:=measured_factors hm A p.delta book par e o z actual
  let out:=assembledOutput hm A book par e o z
  have same:assembledOutput hm A s par e o z=out:=rfl
  refine ⟨e,mono,cut,?_⟩
  rw [same]
  obtain ⟨err,inj,xw,wx,diag,_,_⟩:=measured
  obtain ⟨hq,hs⟩:=actual_accelerated_cutoff p acc
  rw [cap,lev] at mass
  have nonneg:0≤projectorMass o:=Finset.sum_nonneg (fun _ _=>norm_nonneg _)
  refine ⟨sm,zero,one,⟨err,inj,xw,wx,diag⟩,mass.trans (mul_le_mul_of_nonneg_right hs nonneg),?_⟩
  obtain ⟨_,⟨i,j,ne,eq⟩,_⟩:=spectralGap_is_positive_minimum p.order (A+out.perturbation) out.eigenbasis
    out.inverseEigenbasis out.eigenvalues wx diag inj
  have pair:=pairs i j ne
  rw [cap] at pair
  change 1/spectralGap (A+out.perturbation)≤_
  rw [eq]
  exact pair.trans (max_le_max_right _ hq)
end NLARootIndividualReference
end
