module

public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

/-! Transport of the existing SSA safety predicate through an identical
destination/source graph. Literal payloads do not affect this graph.
This makes finite kernel safety certificates reusable with fixed scheme
parameters, without changing resource caps or executing a RAM program. -/
noncomputable section
set_option autoImplicit false
namespace NLANaturalIndexSSACompatibility
open NLANaturalIndexCode NLANaturalIndexSSA

def graph (a : Assignment) : ℕ×List ℕ := (destination a,sources a)

theorem destination_transport (left right : List Assignment)
    (hGraph : left.map graph=right.map graph) (a : Assignment) (ha : a∈left) :
    ∃ b,b∈right ∧ destination a=destination b := by
  have hm : graph a∈right.map graph := by
    rw [←hGraph]
    exact List.mem_map.mpr ⟨a,ha,rfl⟩
  obtain ⟨b,hb,hValue⟩:=List.mem_map.mp hm
  exact ⟨b,hb,(congrArg Prod.fst hValue).symm⟩

theorem safe_of_graph_eq (left right : List Assignment)
    (hGraph : left.map graph=right.map graph) (hRight : Safe right) : Safe left := by
  induction left generalizing right with
  | nil => trivial
  | cons a tail ih =>
    cases right with
    | nil =>
      have hn : graph a::tail.map graph=[] := hGraph
      cases hn
    | cons b rest =>
      have hEq : graph a::tail.map graph=graph b::rest.map graph := hGraph
      have hParts:=List.cons.inj hEq
      have hd : destination a=destination b := congrArg Prod.fst hParts.1
      have hs : sources a=sources b := congrArg Prod.snd hParts.1
      rcases hRight with ⟨hSelf,hDistinct,hSources,hRest⟩
      refine ⟨?_,?_,?_,ih rest hParts.2 hRest⟩
      · rw [hd,hs]
        exact hSelf
      · intro c hc
        obtain ⟨d,hdMem,hdValue⟩:=destination_transport tail rest hParts.2 c hc
        rw [hd,hdValue]
        exact hDistinct d hdMem
      · intro j hj c hc
        obtain ⟨d,hdMem,hdValue⟩:=destination_transport tail rest hParts.2 c hc
        rw [hdValue]
        rw [hs] at hj
        exact hSources j hj d hdMem

end NLANaturalIndexSSACompatibility
end
