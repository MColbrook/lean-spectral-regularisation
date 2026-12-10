module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorCompactionCacheWork

@[expose] public section

/-! Actual row-copy arguments from scan j and produced active count q.
Every multiplication, source/destination address and count is executed;
no selected-index address table or prepared call state is supplied. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorCompactionArguments
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLALocalIterationLowNumeratorCompactionProgram NLALocalIterationLowNumeratorCompactionData
open NLALocalIterationLowNumeratorCompactionCache
open NLALocalIterationLowNumeratorLayout

def setups : List (List Assignment) := [basisAssignments,coefficientAssignments]

theorem setups_safe : ∀ xs∈setups,NLANaturalIndexSSA.Safe xs := by decide

theorem setup_protected (xs : List Assignment) (hx : xs∈setups) (s : MachineState) (i : ℕ) (hi : Protected i) :
    (run xs s).indices i=s.indices i := by
  apply run_index_outside
  have hd : ∀ ys∈setups,∀ a∈ys,¬Protected (destination a) := by
    unfold Protected NLALocalIterationLowNumeratorCore.Protected
      NLALocalIterationLowNumeratorInitializationData.SavedIndex NLALocalIterationLowNumeratorInitializationData.LayoutIndex
      setups basisAssignments coefficientAssignments destination
    decide
  intro a ha he
  exact hd xs hx a ha (he ▸ hi)

theorem setup_outside (xs : List Assignment) (hx : xs∈setups) (s : MachineState) (i : ℕ)
    (hi : NLALocalIterationLowNumeratorCore.Outside i) : (run xs s).indices i=s.indices i := by
  apply run_index_outside
  have hd : ∀ ys∈setups,∀ a∈ys,destination a < 59700 ∨ (119000 <= destination a ∧ destination a < 119200) := by decide
  intro a ha he
  have hh:=hd xs hx a ha
  unfold NLALocalIterationLowNumeratorCore.Outside at hi
  omega

theorem setup_cache {original s : MachineState} {j q : ℕ} (xs : List Assignment) (hx : xs∈setups)
    (h : Cache original j q s) : Cache original j q (run xs s) := NLALocalIterationLowNumeratorCompactionCache.Cache.transfer h (setup_protected xs hx s)

theorem basis_values {original s : MachineState} {j q : ℕ} (h : Cache original j q s) :
    let a:=run basisAssignments s
    Cache original j q a ∧ a.indices 0=original.indices 0 ∧
      a.indices 15=basisStar (original.indices 0) (original.indices 1) (original.indices 31)+2*(j*original.indices 0) ∧
      a.indices 16=compactBasisStar (original.indices 0) (original.indices 1) (original.indices 31)+2*(q*original.indices 0) := by
  let a:=run basisAssignments s
  have hc : Cache original j q a:=setup_cache basisAssignments (by simp [setups]) h
  have he:=NLANaturalIndexSSA.run_equations basisAssignments (setups_safe _ (by simp [setups])) s
  have h141 : a.indices 119141=j*original.indices 0 := by
    have e:=he (.mul 119141 119140 119000) (by simp [basisAssignments])
    change a.indices 119141=a.indices 119140*a.indices 119000 at e
    rw [hc.scan,hc.rows] at e
    exact e.trans (by ring)
  have h142 : a.indices 119142=2*(j*original.indices 0) := by
    have e:=he (.mul 119142 119141 119095) (by simp [basisAssignments])
    change a.indices 119142=a.indices 119141*a.indices 119095 at e
    rw [h141,hc.two] at e
    exact e.trans (by ring)
  have h144 : a.indices 119144=q*original.indices 0 := by
    have e:=he (.mul 119144 119018 119000) (by simp [basisAssignments])
    change a.indices 119144=a.indices 119018*a.indices 119000 at e
    rw [hc.active,hc.rows] at e
    exact e.trans (by ring)
  have h145 : a.indices 119145=2*(q*original.indices 0) := by
    have e:=he (.mul 119145 119144 119095) (by simp [basisAssignments])
    change a.indices 119145=a.indices 119144*a.indices 119095 at e
    rw [h144,hc.two] at e
    exact e.trans (by ring)
  have h143 : a.indices 119143=basisStar (original.indices 0) (original.indices 1) (original.indices 31)+2*(j*original.indices 0) := by
    have e:=he (.add 119143 119020 119142) (by simp [basisAssignments])
    change a.indices 119143=a.indices 119020+a.indices 119142 at e
    rwa [hc.basis_star,h142] at e
  have h146 : a.indices 119146=compactBasisStar (original.indices 0) (original.indices 1) (original.indices 31)+2*(q*original.indices 0) := by
    have e:=he (.add 119146 119035 119145) (by simp [basisAssignments])
    change a.indices 119146=a.indices 119035+a.indices 119145 at e
    rwa [hc.compact_basis_star,h145] at e
  refine ⟨hc,?_,?_,?_⟩
  · have e:=he (.add 0 119000 119093) (by simp [basisAssignments])
    change a.indices 0=a.indices 119000+a.indices 119093 at e
    simpa only [hc.rows,hc.zero,Nat.add_zero] using e
  · have e:=he (.add 15 119143 119093) (by simp [basisAssignments])
    change a.indices 15=a.indices 119143+a.indices 119093 at e
    simpa only [h143,hc.zero,Nat.add_zero] using e
  · have e:=he (.add 16 119146 119093) (by simp [basisAssignments])
    change a.indices 16=a.indices 119146+a.indices 119093 at e
    simpa only [h146,hc.zero,Nat.add_zero] using e

theorem coefficient_values {original s : MachineState} {j q : ℕ} (h : Cache original j q s) :
    let a:=run coefficientAssignments s
    Cache original j q a ∧ a.indices 0=original.indices 1 ∧
      a.indices 15=coefficientPlain (original.indices 0) (original.indices 1) (original.indices 31)+2*(j*original.indices 1) ∧
      a.indices 16=compactCoefficients (original.indices 0) (original.indices 1) (original.indices 31)+2*(q*original.indices 1) := by
  let a:=run coefficientAssignments s
  have hc : Cache original j q a:=setup_cache coefficientAssignments (by simp [setups]) h
  have he:=NLANaturalIndexSSA.run_equations coefficientAssignments (setups_safe _ (by simp [setups])) s
  have h141 : a.indices 119141=j*original.indices 1 := by
    have e:=he (.mul 119141 119140 119001) (by simp [coefficientAssignments])
    change a.indices 119141=a.indices 119140*a.indices 119001 at e
    rw [hc.scan,hc.width] at e
    exact e.trans (by ring)
  have h142 : a.indices 119142=2*(j*original.indices 1) := by
    have e:=he (.mul 119142 119141 119095) (by simp [coefficientAssignments])
    change a.indices 119142=a.indices 119141*a.indices 119095 at e
    rw [h141,hc.two] at e
    exact e.trans (by ring)
  have h144 : a.indices 119144=q*original.indices 1 := by
    have e:=he (.mul 119144 119018 119001) (by simp [coefficientAssignments])
    change a.indices 119144=a.indices 119018*a.indices 119001 at e
    rw [hc.active,hc.width] at e
    exact e.trans (by ring)
  have h145 : a.indices 119145=2*(q*original.indices 1) := by
    have e:=he (.mul 119145 119144 119095) (by simp [coefficientAssignments])
    change a.indices 119145=a.indices 119144*a.indices 119095 at e
    rw [h144,hc.two] at e
    exact e.trans (by ring)
  have h143 : a.indices 119143=coefficientPlain (original.indices 0) (original.indices 1) (original.indices 31)+2*(j*original.indices 1) := by
    have e:=he (.add 119143 119034 119142) (by simp [coefficientAssignments])
    change a.indices 119143=a.indices 119034+a.indices 119142 at e
    rwa [hc.coefficient_plain,h142] at e
  have h146 : a.indices 119146=compactCoefficients (original.indices 0) (original.indices 1) (original.indices 31)+2*(q*original.indices 1) := by
    have e:=he (.add 119146 119036 119145) (by simp [coefficientAssignments])
    change a.indices 119146=a.indices 119036+a.indices 119145 at e
    rwa [hc.compact_coefficients,h145] at e
  refine ⟨hc,?_,?_,?_⟩
  · have e:=he (.add 0 119001 119093) (by simp [coefficientAssignments])
    change a.indices 0=a.indices 119001+a.indices 119093 at e
    simpa only [hc.width,hc.zero,Nat.add_zero] using e
  · have e:=he (.add 15 119143 119093) (by simp [coefficientAssignments])
    change a.indices 15=a.indices 119143+a.indices 119093 at e
    simpa only [h143,hc.zero,Nat.add_zero] using e
  · have e:=he (.add 16 119146 119093) (by simp [coefficientAssignments])
    change a.indices 16=a.indices 119146+a.indices 119093 at e
    simpa only [h146,hc.zero,Nat.add_zero] using e

end NLALocalIterationLowNumeratorCompactionArguments
end
