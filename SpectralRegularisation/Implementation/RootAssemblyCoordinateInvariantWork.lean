module


public import SpectralRegularisation.Implementation.RootAssemblyCoordinateRoundWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyCoordinateInvariant
open NLARootAssemblyCoordinateRound Submodule
open scoped Classical

abbrev E (n : ℕ) := EuclideanSpace ℂ (Fin n)
def ids (n b : ℕ) : Set (Fin n) := {i | i.val<b}
def span {n : ℕ} (f : Fin n → E n) (b : ℕ) := Submodule.span ℂ (f '' ids n b)
def coord {n : ℕ} (k : Fin n) : E n := EuclideanSpace.single k (1:ℂ)

structure Good {n : ℕ} (p : ℕ) (F f : Fin n → E n) (b t : ℕ) : Prop where
  prefix_size : p≤b
  count : b≤n
  independent : LinearIndepOn ℂ f (ids n b)
  original : ∀ i : Fin n, i.val < p → f i=F i
  standard : ∀ i : Fin n, p ≤ i.val → i.val<b → ∃ k : Fin n,f i=coord k
  contains : ∀ k : Fin n, k.val < t → coord k ∈ span f b

theorem good_start {n p : ℕ} (f : Fin n → E n) (hp : p≤n) (h : LinearIndepOn ℂ f (ids n p)) :
    Good p f f p 0 :=
  ⟨le_rfl,hp,h,fun _ _=>rfl,fun _ hp hi=>False.elim (by omega),fun _ h=>False.elim (by omega)⟩

theorem after_ids {n : ℕ} (j : Fin n) : ids n (j.val+1)=insert j (ids n j.val) := by
  ext i
  simp only [ids,Set.mem_ofPred_eq,Set.mem_insert_iff,Fin.ext_iff]
  omega

theorem before_ids {n : ℕ} (j : Fin n) : ids n j.val=Set.Iio j := rfl

theorem congr_before {n : ℕ} (f : Fin n → E n) (j k : Fin n) :
    Set.EqOn (candidate f j k) f (ids n j.val) := by
  intro i hi
  exact Function.update_of_ne (ne_of_lt (show i<j from hi)) _ _

theorem skip {n p : ℕ} (F f : Fin n → E n) (j k : Fin n) (g : Good p F f j.val k.val)
    (inside : coord k∈span f j.val) :
    Good p F (candidate f j k) j.val (k.val+1) := by
  have eq:=congr_before f j k
  have sp : span (candidate f j k) j.val=span f j.val := congrArg (Submodule.span ℂ) eq.image_eq
  refine ⟨g.prefix_size,g.count,g.independent.congr eq.symm,?_,?_,?_⟩
  · intro i hi
    exact (eq (show i.val<j.val from lt_of_lt_of_le hi g.prefix_size)).trans (g.original i hi)
  · intro i hp hi
    obtain ⟨r,er⟩:=g.standard i hp hi
    exact ⟨r,(eq hi).trans er⟩
  · intro r hr
    rw [sp]
    by_cases old : r.val<k.val
    · exact g.contains r old
    · have er : r=k := Fin.ext (by omega)
      simpa [er] using inside

theorem accept {n p : ℕ} (F f : Fin n → E n) (j k : Fin n) (g : Good p F f j.val k.val)
    (outside : coord k∉span f j.val) :
    Good p F (candidate f j k) (j.val+1) (k.val+1) := by
  have eq:=congr_before f j k
  have val : candidate f j k j=coord k := Function.update_self _ _ _
  have pre : LinearIndepOn ℂ (candidate f j k) (ids n j.val) := g.independent.congr eq.symm
  have ex : candidate f j k j∉Submodule.span ℂ (candidate f j k '' ids n j.val) := by
    rw [val,eq.image_eq];exact outside
  have ge : span f j.val ≤ span (candidate f j k) (j.val+1) := by
    unfold span;rw [after_ids,Set.image_insert_eq,eq.image_eq];apply Submodule.span_mono;exact Set.subset_insert _ _
  have incl : coord k ∈ span (candidate f j k) (j.val+1) := by
    apply Submodule.subset_span
    exact ⟨j,show j.val<j.val+1 by omega,val⟩
  refine ⟨by have := g.prefix_size;omega,j.isLt,by rw [after_ids];exact pre.insert ex,?_,?_,?_⟩
  · intro i hi
    exact (eq (show i.val<j.val from lt_of_lt_of_le hi g.prefix_size)).trans (g.original i hi)
  · intro i hp hi
    by_cases old : i.val<j.val
    · obtain ⟨r,hr⟩:=g.standard i hp old
      exact ⟨r,(eq old).trans hr⟩
    · have ei : i=j := Fin.ext (by omega)
      exact ⟨k,ei ▸ val⟩
  · intro r hr
    by_cases old : r.val<k.val
    · exact ge (g.contains r old)
    · have er : r=k := Fin.ext (by omega)
      simpa [er] using incl

theorem finish {n p b t : ℕ} (F f : Fin n → E n) (g : Good p F f b t) (end_ : n≤t ∨ n≤b) :
    b=n ∧ LinearIndependent ℂ f := by
  have hb:=g.count
  have full : b=n := by
    rcases end_ with ht | h
    · let bas := (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
      have hle : Submodule.span ℂ (Set.range bas) ≤ span f b := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        simpa [bas,coord] using g.contains i (lt_of_lt_of_le i.isLt ht)
      rw [bas.span_eq] at hle
      have top : span f b=⊤ := top_unique hle
      let inc : Fin b → ids n b := fun i=>⟨Fin.castLE hb i,i.isLt⟩
      have inj : Function.Injective inc := by intro i j e;exact Fin.ext (congrArg (fun x : ids n b=>x.val.val) e)
      have lin := g.independent.comp inc inj
      have dim:=finrank_span_eq_card lin
      have ran : Set.range (fun i : Fin b=>f (Fin.castLE hb i))=f '' ids n b := by
        ext x
        constructor
        · rintro ⟨i,rfl⟩;exact ⟨_,i.isLt,rfl⟩
        · rintro ⟨i,hi,rfl⟩;exact ⟨⟨i.val,hi⟩,rfl⟩
      change Module.finrank ℂ (Submodule.span ℂ (Set.range (fun i : Fin b=>f (Fin.castLE hb i))))=Fintype.card (Fin b) at dim
      rw [ran,show Submodule.span ℂ (f '' ids n b)=⊤ from top] at dim
      simpa using dim.symm
    · omega
  subst b
  let inc : Fin n → ids n n := fun i=>⟨i,i.isLt⟩
  have inj : Function.Injective inc := by intro i j e;exact congrArg Subtype.val e
  exact ⟨rfl,g.independent.comp inc inj⟩

end NLARootAssemblyCoordinateInvariant
end
