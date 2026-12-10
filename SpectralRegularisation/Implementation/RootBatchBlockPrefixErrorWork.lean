module

public import SpectralRegularisation.Implementation.RootBatchDirectoryContributionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLANodewiseQuotient

def blockPrefix (values : ℕ→ℕ→ℂ) (j i : ℕ) : ℂ:=∑ h∈Finset.range j,values h i

theorem block_prefix_successor (values : ℕ→ℕ→ℂ) (j i : ℕ) :
    blockPrefix values (j+1) i=blockPrefix values j i+values j i :=by
  unfold blockPrefix;rw [Finset.sum_range_succ]

theorem accumulate_error {old new initial sum contribution : ℂ} {e : ℝ} (j : ℕ)
    (start : ‖old-(initial+sum)‖≤(j:ℝ)*e) (step : ‖new-(old+contribution)‖≤e) :
    ‖new-(initial+(sum+contribution))‖≤((j+1:ℕ):ℝ)*e :=by
  have algebra : new-(initial+(sum+contribution))=(new-(old+contribution))+(old-(initial+sum)):=by abel
  rw [algebra]
  calc
    _ ≤ ‖new-(old+contribution)‖+‖old-(initial+sum)‖:=norm_add_le _ _
    _ ≤ e+(j:ℝ)*e:=add_le_add step start
    _ = _:=by push_cast;ring

theorem untouched_group_coordinate {mem out : ℕ→ℝ} {base scratch height i N : ℕ}
    (room : base+2*N≤scratch) (hi : i<N) (inact : height≤ i)
    (old : ∀ x,x<scratch → (x<base ∨ base+2*height≤x) → out x=mem x) :
    complexWord out (base+2*i)=complexWord mem (base+2*i) :=by
  apply Complex.ext <;> apply old <;> omega

theorem add_blocks_at_target {before after origin : ℕ→ℝ} (N base scratch d j : ℕ)
    (value : ℕ→ℕ→ℂ) (room : base+2*N≤scratch)
    (active : ∀ i<d,‖complexWord after (base+2*i)-(complexWord before (base+2*i)+value j i)‖≤1/(100000*(N:ℝ)^10))
    (zero : ∀ i,d≤ i → value j i=0)
    (old : ∀ x,x<scratch → (x<base ∨ base+2*d≤x) → after x=before x)
    (history : ∀ i<N,‖complexWord before (base+2*i)-
      (complexWord origin (base+2*i)+blockPrefix value j i)‖≤(j:ℝ)*(1/(100000*(N:ℝ)^10))) :
    ∀ i<N,‖complexWord after (base+2*i)-
      (complexWord origin (base+2*i)+blockPrefix value (j+1) i)‖≤((j+1:ℕ):ℝ)*(1/(100000*(N:ℝ)^10)) :=by
  intro i hi;rw [block_prefix_successor];apply accumulate_error j (history i hi)
  by_cases inside : i<d
  · exact active i inside
  · rw [zero i (by omega),add_zero,untouched_group_coordinate room hi (by omega) old,sub_self,norm_zero]
    positivity
end NLARootBatch.Packed
end
