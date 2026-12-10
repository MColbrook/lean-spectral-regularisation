module

public import SpectralRegularisation.Implementation.RootAssemblyReusableChildExtractionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 15000
namespace NLARootAssemblyStoredChild
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootLiteralFirstSelection
  NLARootAssemblyFirstStop NLARootAssemblyRetainedCollection NLARootAssemblyRetainedLabels
open scoped Matrix.Norms.L2Operator Classical

/-- The physically stored squared estimates give precisely the frozen unflagged
labels, including equality at 4M. Recomputing labels after correction is not
required by this test. -/
theorem frozen_batch_labels {p:Parameters} (s:MachineState) (scores:Fin p.n→ℝ) (flags:Finset (Fin p.n))
    (nonneg:∀ i,0≤scores i) (marked:∀ i,i∈flags ↔ 4*M p<scores i) (threshold:s.registers 114001=4*M p)
    (words:∀ i:Fin p.n,scoreWord s i=(scores i)^2) (count:s.indices 114013=flags.card):
    (∀ i:Fin p.n,scoreWord s i≤(s.registers 114001)^2 ↔ i∉flags) ∧
    (labels (values p.n (s.indices 114011) s) ((s.registers 114001)^2) p.n).length+s.indices 114013=p.n:=by
  have mpos:0≤M p:=by unfold M;have :=p.radius_positive;positivity
  have test (i:Fin p.n):scoreWord s i≤(s.registers 114001)^2 ↔ i∉flags:=by
    rw [words,threshold,not_congr (marked i),not_lt]
    exact sq_le_sq₀ (nonneg i) (mul_nonneg (by norm_num) mpos)
  let L:=labels (values p.n (s.indices 114011) s) ((s.registers 114001)^2) p.n
  have nd:L.Nodup:=(ordered _ _ _).imp (fun h=>ne_of_lt h)
  have seteq:L.toFinset=flagsᶜ:=by
    ext i
    rw [List.mem_toFinset,Finset.mem_compl]
    change i∈labels (values p.n (s.indices 114011) s) _ p.n ↔ i∉flags
    rw [kept]
    simpa [i.isLt,scoreWord,values,NLAPolynomialDegree.readComplex] using test i
  have eq:L.length=p.n-flags.card:=by
    rw [←List.toFinset_card_of_nodup nd,seteq,Finset.card_compl,Fintype.card_fin]
  have bound:flags.card≤p.n:=by simpa using Finset.card_le_univ flags
  exact ⟨test,by change L.length+_=p.n;rw [eq,count];omega⟩
end NLARootAssemblyStoredChild
end
