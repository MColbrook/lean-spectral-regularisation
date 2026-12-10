module

public import SpectralRegularisation.Implementation.RootSeedOriginalProductsReadyWork

@[expose] public section

/-! The first three actually executed ordinary products: RU, X=RU*S,
and WL. Only the initial source spans are assumptions; all traces are built. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedOriginalProductsFirst
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAMatrixMemoryRefinement NLARootSeedOriginalProductsProgram
  NLARootSeedOriginalProductsState NLARootSeedOriginalProductCall NLARootSeedOriginalProductsReady

def firstSources : List Program := productSources 102018 91063 102110 ++
  productSources 102110 91082 102111 ++ productSources 91064 102017 102112

structure Result (initial current : MachineState) : Prop where
  ready : Ready initial current
  ru : readMatrix current.memory (initial.indices 31) (initial.indices 0)=
    readMatrix initial.memory (initial.indices 18) (initial.indices 0)*
      readMatrix initial.memory (initial.indices 91063) (initial.indices 0)
  x : readMatrix current.memory (initial.indices 31+2*(initial.indices 0*initial.indices 0)) (initial.indices 0)=
    readMatrix initial.memory (initial.indices 18) (initial.indices 0)*
      readMatrix initial.memory (initial.indices 91063) (initial.indices 0)*
        readMatrix initial.memory (initial.indices 91082) (initial.indices 0)
  wl : readMatrix current.memory (initial.indices 31+4*(initial.indices 0*initial.indices 0)) (initial.indices 0)=
    readMatrix initial.memory (initial.indices 91064) (initial.indices 0)*
      readMatrix initial.memory (initial.indices 17) (initial.indices 0)

theorem first_products_correct (initial input : MachineState) (h : Ready initial input)
    (hR : initial.indices 18+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hL : initial.indices 17+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hU : initial.indices 91063+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hW : initial.indices 91064+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hS : initial.indices 91082+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31) :
    ∃ ticks final,ChainExecution firstSources input ticks final ∧
      ticks ≤ 180*(initial.indices 0+1)^3 ∧ Result initial final := by
  have hU0 := h.high_indices 91063 (by decide) (Or.inl (by decide))
  obtain ⟨t1,s1,e1,c1,r1,p1,m1⟩ := h.product_step 102018 91063 102110 (by decide) (by decide) (by decide)
    (by rw [h.right_pointer,h.storage.ru];exact hR)
    (by rw [hU0,h.storage.ru];exact hU) (by rw [h.storage.ru]) (by rw [h.storage.ru];omega)
  have pRU : readMatrix s1.memory (initial.indices 31) (initial.indices 0)=
      readMatrix initial.memory (initial.indices 18) (initial.indices 0)*
        readMatrix initial.memory (initial.indices 91063) (initial.indices 0) := by
    rw [h.storage.ru,h.right_pointer,hU0,h.original_matrix _ hR,h.original_matrix _ hU] at p1
    exact p1
  have hS1 := r1.high_indices 91082 (by decide) (Or.inl (by decide))
  obtain ⟨t2,s2,e2,c2,r2,p2,m2⟩ := r1.product_step 102110 91082 102111 (by decide) (by decide) (by decide)
    (by rw [r1.storage.ru,r1.storage.x])
    (by rw [hS1,r1.storage.x];omega) (by rw [r1.storage.x];omega)
    (by rw [r1.storage.x];omega)
  have pX : readMatrix s2.memory (initial.indices 31+2*(initial.indices 0*initial.indices 0)) (initial.indices 0)=
      readMatrix initial.memory (initial.indices 18) (initial.indices 0)*
        readMatrix initial.memory (initial.indices 91063) (initial.indices 0)*
          readMatrix initial.memory (initial.indices 91082) (initial.indices 0) := by
    rw [r1.storage.x,r1.storage.ru,hS1,pRU,r1.original_matrix _ hS] at p2
    exact p2
  have pRU2 : readMatrix s2.memory (initial.indices 31) (initial.indices 0)=
      readMatrix s1.memory (initial.indices 31) (initial.indices 0) :=
    matrix_prefix _ _ (s1.indices 102111) _ _ (by rw [r1.storage.x]) (fun x hx => m2 x (Or.inl hx))
  have hW2 := r2.high_indices 91064 (by decide) (Or.inl (by decide))
  obtain ⟨t3,s3,e3,c3,r3,p3,m3⟩ := r2.product_step 91064 102017 102112 (by decide) (by decide) (by decide)
    (by rw [hW2,r2.storage.wl];omega)
    (by rw [r2.left_pointer,r2.storage.wl];omega)
    (by rw [r2.storage.wl];omega) (by rw [r2.storage.wl];omega)
  have pWL : readMatrix s3.memory (initial.indices 31+4*(initial.indices 0*initial.indices 0)) (initial.indices 0)=
      readMatrix initial.memory (initial.indices 91064) (initial.indices 0)*
        readMatrix initial.memory (initial.indices 17) (initial.indices 0) := by
    rw [r2.storage.wl,hW2,r2.left_pointer,r2.original_matrix _ hW,r2.original_matrix _ hL] at p3
    exact p3
  have pRU3 : readMatrix s3.memory (initial.indices 31) (initial.indices 0)=
      readMatrix s2.memory (initial.indices 31) (initial.indices 0) :=
    matrix_prefix _ _ (s2.indices 102112) _ _ (by rw [r2.storage.wl];omega) (fun x hx => m3 x (Or.inl hx))
  have pX3 : readMatrix s3.memory (initial.indices 31+2*(initial.indices 0*initial.indices 0)) (initial.indices 0)=
      readMatrix s2.memory (initial.indices 31+2*(initial.indices 0*initial.indices 0)) (initial.indices 0) :=
    matrix_prefix _ _ (s2.indices 102112) _ _ (by rw [r2.storage.wl];omega) (fun x hx => m3 x (Or.inl hx))
  have e12 := NLARootSeedTriangularJoin.chain_append e1 _ _ _ e2
  have e123 := NLARootSeedTriangularJoin.chain_append e12 _ _ _ e3
  exact ⟨t1+t2+t3,s3,e123,by omega,⟨r3,pRU3.trans (pRU2.trans pRU),pX3.trans pX,pWL⟩⟩

end NLARootSeedOriginalProductsFirst
end
