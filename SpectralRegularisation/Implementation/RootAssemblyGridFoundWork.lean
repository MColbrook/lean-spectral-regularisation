module


public import SpectralRegularisation.Implementation.RootAssemblyGridSearchWork
public import SpectralRegularisation.Implementation.RootAssemblyGridScoreFidelityWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyGridSelect
open DeterministicSpectralRegularisation NLARootAssemblyGridTest NLARootAssemblyGridScan
open scoped BigOperators

def coord (q i : ℕ) : ℤ := (i:ℤ)-(q:ℤ)

theorem coord_mem (q i : ℕ) (h : i < 2*q+1) : coord q i∈side q := by
  simp only [side,Finset.mem_Icc,coord];omega

theorem coord_onto (q : ℕ) (a : ℤ) (h : a∈side q) : ∃ i : ℕ, i < 2*q+1 ∧ coord q i=a := by
  simp only [side,Finset.mem_Icc] at h
  have rev:=Int.toNat_of_nonneg (show 0≤a+(q:ℤ) by omega)
  refine ⟨(a+(q:ℤ)).toNat,?_,?_⟩
  · omega
  · unfold coord;omega

theorem gridpoint {col : Bool} (s : MachineState) (q i : ℕ) (start : s.registers (candidate col)=-(q:ℝ)) :
    point col s i=(coord q i:ℝ) := by
  simp [point,start,coord];ring

theorem row_found {s f : MachineState} {q : ℕ} (x y R : ℕ→ℝ)
    (h : SoFar false s (s.indices 21) f) (width : s.indices 21=2*q+1)
    (table : Records s.memory (s.indices 16) (s.indices 11) x y R)
    (start : s.registers 8=-(q:ℝ)) (test : s.registers 12=2*(q:ℝ)+1)
    (pos : ∀ i : Fin (s.indices 11),1≤R i)
    (budget : (∑ i : Fin (s.indices 11),25*(R i)^2)<(2*(q:ℝ)+1)^2) :
    ∃ a∈side q,f.registers 13=(a:ℝ) ∧ rowScore (fun i : Fin (s.indices 11)=>x i) (fun i=>R i) a<2*(q:ℝ)+1 := by
  let score:=rowScore (fun i : Fin (s.indices 11)=>x i) (fun i=>R i)
  have link (i : ℕ) : Good false s i ↔ score (coord q i)<2*(q:ℝ)+1 := by
    unfold Good atPoint
    simp only [gridpoint (col:=false) s q i start,test,Bool.false_eq_true,if_false]
    rw [row_read _ _ _ _ _ _ _ _ table]
  obtain ⟨a,ha,good⟩:=exists_row (fun i : Fin (s.indices 11)=>x i) (fun i=>R i) q pos budget
  obtain ⟨j,hj,ej⟩:=coord_onto q a ha
  obtain ⟨k,hk,hg,ev⟩:=h.seen ⟨j,by omega,(link j).mpr (ej ▸ good)⟩
  exact ⟨coord q k,coord_mem q k (by omega),ev.trans (gridpoint (col:=false) s q k start),(link k).mp hg⟩

theorem column_found {s f : MachineState} {q : ℕ} (x y R : ℕ→ℝ) (a : ℤ)
    (h : SoFar true s (s.indices 21) f) (width : s.indices 21=2*q+1)
    (table : Records s.memory (s.indices 16) (s.indices 11) x y R)
    (rx : s.registers 8=(a:ℝ)) (start : s.registers 9=-(q:ℝ)) (test : s.registers 12=1)
    (pos : ∀ i : Fin (s.indices 11),1≤R i)
    (good : rowScore (fun i : Fin (s.indices 11)=>x i) (fun i=>R i) a<2*(q:ℝ)+1) :
    ∃ b∈side q,f.registers 13=(b:ℝ) ∧ ∀ i : Fin (s.indices 11),R i<max (|(a:ℝ)-x i|) (|(b:ℝ)-y i|) := by
  have link (i : ℕ) : Good true s i ↔ ∀ j : Fin (s.indices 11),R j<max (|(a:ℝ)-x j|) (|(coord q i:ℝ)-y j|) := by
    unfold Good atPoint
    simp only [gridpoint (col:=true) s q i start,test,if_true,rx]
    exact column_read _ _ _ _ _ _ _ _ table pos
  obtain ⟨b,hb,ok⟩:=choose_column (fun i : Fin (s.indices 11)=>x i) (fun i=>y i) (fun i=>R i) q a pos good
  obtain ⟨j,hj,ej⟩:=coord_onto q b hb
  obtain ⟨k,hk,hg,ev⟩:=h.seen ⟨j,by omega,(link j).mpr (ej ▸ ok)⟩
  exact ⟨coord q k,coord_mem q k (by omega),ev.trans (gridpoint (col:=true) s q k start),(link k).mp hg⟩

end NLARootAssemblyGridSelect
end
