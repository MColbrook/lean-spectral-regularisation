module

public import SpectralRegularisation.Implementation.RootSeedOriginalProductsFirstWork

@[expose] public section

/-! The last three executed products write Y=V*W*L and B=R*U*Tshift*W*L,
while retaining X. No product trace or matrix value is supplied as input. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedOriginalProductsLast
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAMatrixMemoryRefinement NLARootSeedOriginalProductsProgram
  NLARootSeedOriginalProductsState NLARootSeedOriginalProductCall NLARootSeedOriginalProductsReady

def lastSources : List Program := productSources 91083 102112 102113 ++
  productSources 102110 91080 102114 ++ productSources 102114 102112 102115

structure Result (initial current : MachineState) : Prop where
  ready : Ready initial current
  x : readMatrix current.memory (initial.indices 31+2*(initial.indices 0*initial.indices 0)) (initial.indices 0)=
    readMatrix initial.memory (initial.indices 18) (initial.indices 0)*
      readMatrix initial.memory (initial.indices 91063) (initial.indices 0)*
        readMatrix initial.memory (initial.indices 91082) (initial.indices 0)
  y : readMatrix current.memory (initial.indices 31+6*(initial.indices 0*initial.indices 0)) (initial.indices 0)=
    readMatrix initial.memory (initial.indices 91083) (initial.indices 0)*
      readMatrix initial.memory (initial.indices 91064) (initial.indices 0)*
        readMatrix initial.memory (initial.indices 17) (initial.indices 0)
  b : readMatrix current.memory (initial.indices 31+10*(initial.indices 0*initial.indices 0)) (initial.indices 0)=
    readMatrix initial.memory (initial.indices 18) (initial.indices 0)*
      readMatrix initial.memory (initial.indices 91063) (initial.indices 0)*
        readMatrix initial.memory (initial.indices 91080) (initial.indices 0)*
          readMatrix initial.memory (initial.indices 91064) (initial.indices 0)*
            readMatrix initial.memory (initial.indices 17) (initial.indices 0)

theorem last_products_correct (initial input : MachineState) (h : NLARootSeedOriginalProductsFirst.Result initial input)
    (hV : initial.indices 91083+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hT : initial.indices 91080+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31) :
    ∃ ticks final,ChainExecution lastSources input ticks final ∧
      ticks ≤ 180*(initial.indices 0+1)^3 ∧ Result initial final := by
  have hv0 := h.ready.high_indices 91083 (by decide) (Or.inl (by decide))
  obtain ⟨t1,s1,e1,c1,r1,p1,m1⟩ := h.ready.product_step 91083 102112 102113 (by decide) (by decide) (by decide)
    (by rw [hv0,h.ready.storage.y];omega)
    (by rw [h.ready.storage.wl,h.ready.storage.y];omega)
    (by rw [h.ready.storage.y];omega) (by rw [h.ready.storage.y];omega)
  have pY : readMatrix s1.memory (initial.indices 31+6*(initial.indices 0*initial.indices 0)) (initial.indices 0)=
      readMatrix initial.memory (initial.indices 91083) (initial.indices 0)*
        readMatrix initial.memory (initial.indices 91064) (initial.indices 0)*
          readMatrix initial.memory (initial.indices 17) (initial.indices 0) := by
    rw [h.ready.storage.y,hv0,h.ready.storage.wl,h.ready.original_matrix _ hV,h.wl] at p1
    simpa only [mul_assoc] using p1
  have pRU1 : readMatrix s1.memory (initial.indices 31) (initial.indices 0)=
      readMatrix input.memory (initial.indices 31) (initial.indices 0) :=
    matrix_prefix _ _ (input.indices 102113) _ _ (by rw [h.ready.storage.y];omega) (fun x hx => m1 x (Or.inl hx))
  have pWL1 : readMatrix s1.memory (initial.indices 31+4*(initial.indices 0*initial.indices 0)) (initial.indices 0)=
      readMatrix input.memory (initial.indices 31+4*(initial.indices 0*initial.indices 0)) (initial.indices 0) :=
    matrix_prefix _ _ (input.indices 102113) _ _ (by rw [h.ready.storage.y];omega) (fun x hx => m1 x (Or.inl hx))
  have ht1 := r1.high_indices 91080 (by decide) (Or.inl (by decide))
  obtain ⟨t2,s2,e2,c2,r2,p2,m2⟩ := r1.product_step 102110 91080 102114 (by decide) (by decide) (by decide)
    (by rw [r1.storage.ru,r1.storage.intermediate];omega)
    (by rw [ht1,r1.storage.intermediate];omega)
    (by rw [r1.storage.intermediate];omega) (by rw [r1.storage.intermediate];omega)
  have pM : readMatrix s2.memory (initial.indices 31+8*(initial.indices 0*initial.indices 0)) (initial.indices 0)=
      readMatrix initial.memory (initial.indices 18) (initial.indices 0)*
        readMatrix initial.memory (initial.indices 91063) (initial.indices 0)*
          readMatrix initial.memory (initial.indices 91080) (initial.indices 0) := by
    rw [r1.storage.intermediate,r1.storage.ru,ht1,pRU1,h.ru,r1.original_matrix _ hT] at p2
    exact p2
  have pWL2 : readMatrix s2.memory (initial.indices 31+4*(initial.indices 0*initial.indices 0)) (initial.indices 0)=
      readMatrix s1.memory (initial.indices 31+4*(initial.indices 0*initial.indices 0)) (initial.indices 0) :=
    matrix_prefix _ _ (s1.indices 102114) _ _ (by rw [r1.storage.intermediate];omega) (fun x hx => m2 x (Or.inl hx))
  have pY2 : readMatrix s2.memory (initial.indices 31+6*(initial.indices 0*initial.indices 0)) (initial.indices 0)=
      readMatrix s1.memory (initial.indices 31+6*(initial.indices 0*initial.indices 0)) (initial.indices 0) :=
    matrix_prefix _ _ (s1.indices 102114) _ _ (by rw [r1.storage.intermediate];omega) (fun x hx => m2 x (Or.inl hx))
  obtain ⟨t3,s3,e3,c3,r3,p3,m3⟩ := r2.product_step 102114 102112 102115 (by decide) (by decide) (by decide)
    (by rw [r2.storage.intermediate,r2.storage.b];omega)
    (by rw [r2.storage.wl,r2.storage.b];omega)
    (by rw [r2.storage.b];omega) (by rw [r2.storage.b];omega)
  have pB : readMatrix s3.memory (initial.indices 31+10*(initial.indices 0*initial.indices 0)) (initial.indices 0)=
      readMatrix initial.memory (initial.indices 18) (initial.indices 0)*
        readMatrix initial.memory (initial.indices 91063) (initial.indices 0)*
          readMatrix initial.memory (initial.indices 91080) (initial.indices 0)*
            readMatrix initial.memory (initial.indices 91064) (initial.indices 0)*
              readMatrix initial.memory (initial.indices 17) (initial.indices 0) := by
    rw [r2.storage.b,r2.storage.intermediate,r2.storage.wl,pM,pWL2,pWL1,h.wl] at p3
    simpa only [mul_assoc] using p3
  have pY3 : readMatrix s3.memory (initial.indices 31+6*(initial.indices 0*initial.indices 0)) (initial.indices 0)=
      readMatrix s2.memory (initial.indices 31+6*(initial.indices 0*initial.indices 0)) (initial.indices 0) :=
    matrix_prefix _ _ (s2.indices 102115) _ _ (by rw [r2.storage.b];omega) (fun x hx => m3 x (Or.inl hx))
  have pX1 : readMatrix s1.memory (initial.indices 31+2*(initial.indices 0*initial.indices 0)) (initial.indices 0)=
      readMatrix input.memory (initial.indices 31+2*(initial.indices 0*initial.indices 0)) (initial.indices 0) :=
    matrix_prefix _ _ (input.indices 102113) _ _ (by rw [h.ready.storage.y];omega) (fun x hx => m1 x (Or.inl hx))
  have pX2 : readMatrix s2.memory (initial.indices 31+2*(initial.indices 0*initial.indices 0)) (initial.indices 0)=
      readMatrix s1.memory (initial.indices 31+2*(initial.indices 0*initial.indices 0)) (initial.indices 0) :=
    matrix_prefix _ _ (s1.indices 102114) _ _ (by rw [r1.storage.intermediate];omega) (fun x hx => m2 x (Or.inl hx))
  have pX3 : readMatrix s3.memory (initial.indices 31+2*(initial.indices 0*initial.indices 0)) (initial.indices 0)=
      readMatrix s2.memory (initial.indices 31+2*(initial.indices 0*initial.indices 0)) (initial.indices 0) :=
    matrix_prefix _ _ (s2.indices 102115) _ _ (by rw [r2.storage.b];omega) (fun x hx => m3 x (Or.inl hx))
  have e12 := NLARootSeedTriangularJoin.chain_append e1 _ _ _ e2
  have e123 := NLARootSeedTriangularJoin.chain_append e12 _ _ _ e3
  exact ⟨t1+t2+t3,s3,e123,by omega,
    ⟨r3,pX3.trans (pX2.trans (pX1.trans h.x)),pY3.trans (pY2.trans pY),pB⟩⟩

end NLARootSeedOriginalProductsLast
end
