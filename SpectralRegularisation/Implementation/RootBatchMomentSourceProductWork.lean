module

public import SpectralRegularisation.Implementation.RootBatchMomentFeatureColumnWork
public import SpectralRegularisation.Implementation.RootBatchResidentMomentProductWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode
open NLARootBatch.Packed
open NLANodewiseQuotient
open scoped BigOperators
def sourceProductSetup : List Assignment := [.literal 191125 0,.add 185203 132701 191125]
def sourceProductPublish : List Assignment := [.literal 191125 0,.add 185356 184102 191125]
def sourceMomentProduct := sequenceProgram (program sourceProductSetup)
  (sequenceProgram featureColumn (sequenceProgram residentMomentProduct (program sourceProductPublish)))
theorem source_moment_product {N b rows w : ℕ} {mat : Bool→ℕ→ℕ→ℝ}
    (a : MachineState) (pc : a.pc=0) (resident : ResidentR a N b rows w mat)
    (width column : ℕ) (wh : a.indices 191111=width) (ch : a.indices 191112=column)
    (valid : column<width) (span : a.indices 191110+2*(w*width)≤a.indices 31)
    (F : ℕ→ℂ)
    (input : ∀ j,j<w → NLAPolynomialDegree.readComplex a.memory (a.indices 191110) (j*width+column)=F j)
    (bounded : ∀ j,j<w → ‖F j‖≤2) :
    ∃ t f,execute sourceMomentProduct t a=some f ∧ Halted sourceMomentProduct f ∧
      t≤4*(w*(7*(26*b)+37)+rows*(7*(26*b)+27)+34)+30*rows+28*w+77 ∧
      f.indices 185356=a.indices 31+2*width+6*w+4*rows ∧
      f.indices 31=a.indices 31+2*width+6*w+6*rows ∧
      (∀ i,i<rows →
        ‖NLAPolynomialDegree.readComplex f.memory (f.indices 185356) i-
          (4:ℂ)*(∑ j∈Finset.range w,(⟨mat false i j,mat true i j⟩:ℂ)*F j)‖≤16*rowTolerance N b) ∧
      (∀ x,x<a.indices 31 → f.memory x=a.memory x) := by
  obtain ⟨setup,hs,_⟩ := program_correct sourceProductSetup a pc
  let z := {run sourceProductSetup a with pc:=0}
  have zi (k : ℕ) (out : k≠185203 ∧ k≠191125) : z.indices k=a.indices k := by
    simp [z,sourceProductSetup,run,applyAssignment,destination,NLANaturalIndexCode.value,out.1,out.2]
  have zm : z.memory=a.memory := run_memory _ _
  have zr : z.registers=a.registers := run_reals _ _
  have zfront : z.indices 31=a.indices 31 := zi _ (by decide)
  have zwidth : z.indices 185203=w := by
    simp [z,sourceProductSetup,run,applyAssignment,destination,NLANaturalIndexCode.value,resident.count]
  have rz : ResidentR z N b rows w mat := by
    apply transport_resident_r resident
    · intro k hk
      simp only [residentIndexPorts,List.mem_cons,List.not_mem_nil,or_false] at hk
      rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact zi _ (by decide)
    · intro k _;exact congrFun zr k
    · exact zfront.ge
    · intro x _;exact congrFun zm x
  obtain ⟨u,c,columnRun,hc,cost,cp,ct,vec,cm,ci,cr⟩ := gather_feature_column z rfl w width column zwidth
    ((zi _ (by decide)).trans wh) ((zi _ (by decide)).trans ch) valid
    (by rw [zi _ (by decide),zfront];exact span)
  have rc : ResidentR c N b rows w mat := by
    apply transport_resident_r rz
    · intro k hk
      simp only [residentIndexPorts,List.mem_cons,List.not_mem_nil,or_false] at hk
      rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        exact ci _ (by decide) (by decide) (Or.inl (by decide))
    · intro k hk
      simp only [residentRealPorts,List.mem_cons,List.not_mem_nil,or_false] at hk
      rcases hk with rfl|rfl|rfl|rfl <;> exact cr _ (by decide)
    · rw [ct];omega
    · exact cm
  have vector (j : ℕ) (hj : j<w) :
      complexWord c.memory (c.indices 132790+2*j)=F j := by
    change NLAPolynomialDegree.readComplex c.memory (c.indices 132790) j=F j
    rw [vec j hj,zm,zi _ (by decide)];exact input j hj
  have amp (j : ℕ) (hj : j<w) :
      ‖complexWord c.memory (c.indices 132790+2*j)‖≤16*(N:ℝ)*groupScale b := by
    rw [vector j hj]
    have so : 1≤groupScale b := by
      unfold groupScale
      exact_mod_cast Nat.one_le_pow _ _ (by decide : 0<2)
    have nn : (2:ℝ)≤N := by exact_mod_cast resident.positive
    nlinarith [bounded j hj]
  let c0 := {c with pc:=0}
  have rc0 : ResidentR c0 N b rows w mat :=
    transport_resident_r rc (fun _ _=>rfl) (fun _ _=>rfl) le_rfl (fun _ _=>rfl)
  have inputSpan : c.indices 132790+2*w≤c.indices 31 := by omega
  obtain ⟨v,g,product,hg,price,pp,pt,values,old⟩ := resident_moment_product c0 rfl rc0 inputSpan amp
  dsimp only [c0] at pp pt old
  let g0 := {g with pc:=0}
  obtain ⟨publish,hp,_⟩ := program_correct sourceProductPublish g0 rfl
  let f := relocateState (program sourceProductSetup).length
    (relocateState featureColumn.length (relocateState residentMomentProduct.length (run sourceProductPublish g0)))
  have fm : f.memory=g.memory := run_memory _ _
  have fp : f.indices 185356=g.indices 184102 := by
    simp [f,g0,relocateState,sourceProductPublish,run,applyAssignment,destination,NLANaturalIndexCode.value]
  have ft : f.indices 31=g.indices 31 := by
    simp [f,g0,relocateState,sourceProductPublish,run,applyAssignment,destination,NLANaturalIndexCode.value]
  have raw (j : ℕ) (hj : j<w) :
      (⟨rawComponent (installedR c0) false j,rawComponent (installedR c0) true j⟩:ℂ)=F j := by
    change splitInput (installedR c0) j=F j
    exact (installed_r_input c0 j).trans (vector j hj)
  have target (i : ℕ) : trueComplexProduct (installedR c0) w mat i=
      ∑ j∈Finset.range w,(⟨mat false i j,mat true i j⟩:ℂ)*F j := by
    unfold trueComplexProduct
    apply Finset.sum_congr rfl
    intro j hj;rw [raw j (Finset.mem_range.mp hj)]
  refine ⟨2+1+(u+1+(v+1+2)),f,
    execute_sequence _ _ _ _ _ _ _ setup hs (execute_sequence _ _ _ _ _ _ _ columnRun hc
      (execute_sequence _ _ _ _ _ _ _ product hg publish)),
    halted_sequence _ _ _ (halted_sequence _ _ _ (halted_sequence _ _ _ hp)),
    by omega,?_,?_,?_,?_⟩
  · rw [fp,pp,ct,zfront];omega
  · rw [ft,pt,ct,zfront];omega
  · intro i hi
    rw [fm,fp,←target i]
    exact values i hi
  · intro x hx
    exact (congrFun fm x).trans ((old x (by rw [ct,zfront];omega)).trans
      ((cm x (by rw [zfront];exact hx)).trans (congrFun zm x)))
#print axioms source_moment_product
end NLARootBatch.MomentConstruction
end
