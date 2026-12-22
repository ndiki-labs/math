module
import all C13SmallCliqueMarkedPathBound
import all C13Order45CutBound
import all C13Order45TuranReturn
import all Erdos556.IndexedPaths

/-! A three-edge return between vertices of H is forbidden. Count the
edges of H ∪ R jointly by the number of rows meeting H at least twice. -/
namespace Erdos556External.C13LightThreeEdgeCut

open RamseyC12 C13PathsOnDisjointSets C13CliqueTenRowLedger
open C13PartitionEdgeLedger (directed diagonal symmetric)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

def small (u : Nat) : Nat := min u (u*(u-1)/2)

private def turanValue (r k : Nat) : Nat :=
  (r ^ 2 - (r % k) ^ 2) * (k - 1) / (2 * k) + (r % k).choose 2

private theorem turan_eq (r k : Nat) : turanValue r k=SimpleGraph.turanNumber r k :=
  SimpleGraph.turanNumber_eq.symm

def dense (k u r q : Nat) : Nat :=
  if 2≤u then
    max (small u+2*q) (u*q)+(r-q)+min
      (((q-1)*turanValue r k+turanValue (r-q) k)/q)
      (turanValue (r-q) k+(q-1)*(r-q))
  else 0

def cap (k u r : Nat) : Nat :=
  max (small u+min (u*r) r+turanValue r k)
    ((Finset.range (r+1)).sup (dense k u r))

private theorem four {n : Nat} {G : Graph n} {H R : Finset (Fin n)}
    (free : ∀ x∈H,∀ y∈H,¬Nonempty (On (relation G) 3 x y (↑(H∪R) : Set (Fin n))))
    {x a b y : Fin n} (hx : x∈H) (hy : y∈H) (ha : a∈H∪R) (hb : b∈H∪R)
    (nodup : [x,a,b,y].Nodup) (xa : G.adj x a=true) (ab : G.adj a b=true)
    (by' : G.adj b y=true) : False := by
  let P : Erdos556.OddWindows.Path (relation G).Adj 4 :=
    Erdos556.IndexedPaths.ofList [x,a,b,y]
      ⟨nodup,.cons xa (.cons ab (.cons by' (.single _)))⟩ rfl
  exact free x hx y hy ⟨⟨⟨P.vertex,P.injective,rfl,rfl,P.step⟩,by
    intro i
    fin_cases i
    · exact Finset.mem_union_left _ hx
    · exact ha
    · exact hb
    · exact Finset.mem_union_left _ hy⟩⟩

private theorem small_edges {n : Nat} (G : Graph n) (S : Finset (Fin n)) (fit : S.card≤34)
    (free : C13SmallCliqueMarkedPathBound.Free G S 3) :
    G.edgeCountIn S.toList≤small S.card := by
  have pathCap := C13SmallCliqueMarkedPathBound.paid G S (by decide : 1≤3) free
  have complete := C13CliqueNineShortBudget.edges_cap G S
  have pairs : ∀ u : Fin 35,(RamseyC9.edgePairs u.val).length=u.val*(u.val-1)/2 := by decide +kernel
  rw [show (RamseyC9.edgePairs S.card).length=S.card*(S.card-1)/2 from pairs ⟨S.card,by omega⟩] at complete
  exact le_min (by omega) complete

private theorem no_edges {n : Nat} (G : Graph n) (S : Finset (Fin n))
    (none : ∀ x∈S,∀ y∈S,G.adj x y≠true) : G.edgeCountIn S.toList=0 := by
  have zero : directed G S S=0 := by
    unfold directed
    exact Finset.sum_eq_zero (fun x hx=>Finset.sum_eq_zero (fun y hy=>ite_eq_right (none x hx y hy)))
  rw [diagonal] at zero
  omega

theorem paid {n k : Nat} (G : Graph n) (H R : Finset (Fin n))
    (apart : Disjoint H R) (fit : H.card≤34)
    (turan : ∀ S⊆R,G.edgeCountIn S.toList≤SimpleGraph.turanNumber S.card k)
    (free : ∀ x∈H,∀ y∈H,¬Nonempty (On (relation G) 3 x y (↑(H∪R) : Set (Fin n)))) :
    G.edgeCountIn (H∪R).toList≤cap k H.card R.card := by
  classical
  let A := R.filter (fun z=>2≤(row G H z).card)
  let Z := R.filter (fun z=>(row G H z).card=0)
  have aSub : A⊆R := Finset.filter_subset _ _
  have zSub : Z⊆R := Finset.filter_subset _ _
  have az : Disjoint A Z := Finset.disjoint_left.mpr (by
    intro z a z'
    have a' := (Finset.mem_filter.mp a).2
    have z'' := (Finset.mem_filter.mp z').2
    omega)
  have sep {x y : Fin n} (hx : x∈H) (hy : y∈R) : x≠y :=
    fun e=>(Finset.disjoint_left.mp apart) hx (e.symm ▸ hy)
  have fromRow {z x : Fin n} (h : x∈row G H z) : x∈H ∧ G.adj z x=true := Finset.mem_filter.mp h
  have restrict {S : Finset (Fin n)} (sub : S⊆H) : C13SmallCliqueMarkedPathBound.Free G S 3 := by
    intro x y
    rintro ⟨P⟩
    exact free x (sub (head_mem P)) y (sub (tail_mem P))
      ⟨P.path,fun i=>Finset.mem_union_left _ (sub (P.contained i))⟩
  have hBase := small_edges G H fit (restrict (fun _ h=>h))
  have rBase := turan R (fun _ h=>h)
  have edgeSplit := (liveEdgeSplit%) G H R apart
  rw [symmetric G H R] at edgeSplit
  by_cases empty : A.Nonempty
  · obtain ⟨z,hz,maximal⟩ := Finset.exists_max_image R (fun w=>(row G H w).card)
      (empty.mono aSub)
    let s := (row G H z).card
    have large : 2≤s := by
      obtain ⟨w,hw⟩ := empty
      exact ((Finset.mem_filter.mp hw).2).trans (maximal w (aSub hw))
    have fitS : s≤H.card := Finset.card_le_card (Finset.filter_subset _ _)
    have isolated (w : Fin n) (hw : w∈A) (v : Fin n) (hv : v∈R) (edge : G.adj w v=true) :
        v∈Z := by
      have ne : w≠v := fun e=>(relation G).loopless w (e.symm ▸ edge)
      by_contra miss
      have positive : 0<(row G H v).card := by
        by_contra! zero
        exact miss (Finset.mem_filter.mpr ⟨hv,by omega⟩)
      obtain ⟨y,hy⟩ := Finset.card_pos.mp positive
      have wTwo := (Finset.mem_filter.mp hw).2
      have room : 0<((row G H w).erase y).card := by
        by_cases yin : y∈row G H w
        · rw [Finset.card_erase_of_mem yin]
          omega
        rw [Finset.erase_eq_of_notMem yin]
        omega
      obtain ⟨x,hx⟩ := Finset.card_pos.mp room
      obtain ⟨xy,xrow⟩ := Finset.mem_erase.mp hx
      obtain ⟨xH,wx⟩ := fromRow xrow
      obtain ⟨yH,vy⟩ := fromRow hy
      exact four free xH yH (Finset.mem_union_right _ (aSub hw)) (Finset.mem_union_right _ hv)
        (by simp [sep xH (aSub hw),sep xH hv,xy,ne,(sep yH (aSub hw)).symm,(sep yH hv).symm])
        ((relation G).symmetric wx) edge vy
    let X := R \ A
    let Y := X \ Z
    have zX : Z⊆X := fun v hv=>Finset.mem_sdiff.mpr
      ⟨zSub hv,fun ha=>(Finset.disjoint_left.mp az) ha hv⟩
    have xa : Disjoint A X := Finset.disjoint_left.mpr (fun _ a x=>(Finset.mem_sdiff.mp x).2 a)
    have cover : A∪X=R := Finset.union_sdiff_of_subset aSub
    have splitR := (liveEdgeSplit%) G A X xa
    have noA := no_edges G A (by
      intro v hv w hw edge
      exact (Finset.disjoint_left.mp az) hw (isolated v hv w (aSub hw) edge))
    have each (v : Fin n) (hv : v∈A) : (row G X v).card≤Z.card := by
      apply Finset.card_le_card
      intro w hw
      obtain ⟨wx,vw⟩ := Finset.mem_filter.mp hw
      exact isolated v hv w (Finset.sdiff_subset wx) vw
    have aCut := Finset.sum_le_sum each
    rw [Finset.sum_const,Nat.nsmul_eq_mul,←directed_rows] at aCut
    have xSize : X.card=R.card-A.card := Finset.card_sdiff_of_subset aSub
    have ySize : Y.card=R.card-A.card-Z.card := by
      rw [show Y.card=X.card-Z.card from Finset.card_sdiff_of_subset zX,xSize]
    have rOther := turan X Finset.sdiff_subset
    rw [cover,noA] at splitR
    rw [xSize] at rOther
    have rSecond : G.edgeCountIn R.toList≤SimpleGraph.turanNumber (R.card-A.card) k+A.card*Z.card := by
      omega
    have rk (v : Fin n) (hv : v∈Y) : (row G H v).card≤1 := by
      by_contra! many
      have cx := (Finset.mem_sdiff.mp hv).1
      exact (Finset.mem_sdiff.mp cx).2 (Finset.mem_filter.mpr ⟨Finset.sdiff_subset cx,many⟩)
    have zk (v : Fin n) (hv : v∈Z) : (row G H v).card≤0 := by
      exact (Finset.mem_filter.mp hv).2.le
    have zs := Finset.sum_le_sum zk
    have ys := Finset.sum_le_sum rk
    have aMax := Finset.sum_le_sum (s:=A) (fun v hv=>maximal v (aSub hv))
    have zApart : Disjoint Z Y := Finset.disjoint_left.mpr (fun _ z y=>(Finset.mem_sdiff.mp y).2 z)
    have coverX : Z∪Y=X := Finset.union_sdiff_of_subset zX
    have totalCut := Finset.sum_union (f:=fun v=>(row G H v).card) xa
    have restCut := Finset.sum_union (f:=fun v=>(row G H v).card) zApart
    rw [cover] at totalCut
    rw [coverX] at restCut
    simp only [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_zero,Nat.mul_one] at zs ys aMax
    have xCut : directed G R H≤A.card*s+(R.card-A.card-Z.card) := by
      rw [directed_rows]
      change ∑ v∈A,(row G H v).card≤A.card*s at aMax
      omega
    have hCharge : G.edgeCountIn H.toList+A.card*s≤max (small H.card+2*A.card) (H.card*A.card) := by
      by_cases two : s≤2
      · have charged := Nat.mul_le_mul_left A.card two
        rw [Nat.mul_comm A.card 2] at charged
        exact (by omega : G.edgeCountIn H.toList+A.card*s≤small H.card+2*A.card).trans (le_max_left _ _)
      let N := row G H z
      let K := H \ N
      have subN : N⊆H := Finset.filter_subset _ _
      have edgeNone (y : Fin n) (hy : y∈N) (w : Fin n) (hw : w∈H) (yw : G.adj y w=true) :
          False := by
        have ne : y≠w := fun e=>(relation G).loopless y (e.symm ▸ yw)
        have hzIn : z∈R := hz
        have Nsize : 3≤N.card := by change 3≤s;omega
        have etc : 0<((N.erase y).erase w).card := by
          by_cases inside : w∈N.erase y
          · rw [Finset.card_erase_of_mem inside,Finset.card_erase_of_mem hy]
            omega
          rw [Finset.erase_eq_of_notMem inside,Finset.card_erase_of_mem hy]
          omega
        obtain ⟨x,hx⟩ := Finset.card_pos.mp etc
        obtain ⟨xw,hx'⟩ := Finset.mem_erase.mp hx
        obtain ⟨xy,xN⟩ := Finset.mem_erase.mp hx'
        obtain ⟨xH,zx⟩ := fromRow xN
        obtain ⟨yH,zy⟩ := fromRow hy
        exact four free xH hw (Finset.mem_union_right _ hzIn) (Finset.mem_union_left _ yH)
          (by simp [sep xH hzIn,xy,xw,ne,(sep yH hzIn).symm,(sep hw hzIn).symm])
          ((relation G).symmetric zx) zy yw
      have separated : Disjoint N K := Finset.disjoint_left.mpr (fun _ a b=>(Finset.mem_sdiff.mp b).2 a)
      have splitH := (liveEdgeSplit%) G N K separated
      rw [Finset.union_sdiff_of_subset subN] at splitH
      have noN := no_edges G N (fun v hv w hw e=>edgeNone v hv w (subN hw) e)
      have noCut : directed G N K=0 := by
        unfold directed
        exact Finset.sum_eq_zero (fun v hv=>Finset.sum_eq_zero (fun w hw=>
          ite_eq_right (edgeNone v hv w (Finset.sdiff_subset hw))))
      rw [noN,noCut] at splitH
      have left := C13SmallCliqueMarkedPathBound.paid G K (by decide : 1≤3) (restrict Finset.sdiff_subset)
      have kSize : K.card=H.card-s := Finset.card_sdiff_of_subset subN
      rw [kSize] at left
      have positive : 0<A.card := Finset.card_pos.mpr empty
      have hEdges : G.edgeCountIn H.toList≤H.card-s := by omega
      have enough := Nat.mul_le_mul_left (H.card-s) (show 1≤A.card by omega)
      rw [Nat.mul_one] at enough
      calc
        G.edgeCountIn H.toList+A.card*s≤(H.card-s)*A.card+A.card*s :=
          Nat.add_le_add_right (hEdges.trans enough) _
        _ = H.card*A.card := by
          rw [Nat.mul_comm A.card s,←Nat.add_mul,show H.card-s+s=H.card by omega]
        _ ≤ _ := le_max_right _ _
    have enough : 0<A.card := Finset.card_pos.mpr empty
    have mix₁ := Nat.mul_le_mul_left (A.card-1) rBase
    have mix₂ := rSecond
    have cancel (z : Nat) : (A.card-1)*z+z=A.card*z := by
      conv_lhs => rhs; rw [←Nat.one_mul z]
      rw [←Nat.add_mul,show A.card-1+1=A.card by omega]
    have spill :
        G.edgeCountIn R.toList+(R.card-A.card-Z.card)≤(R.card-A.card)+
          ((A.card-1)*SimpleGraph.turanNumber R.card k+
            SimpleGraph.turanNumber (R.card-A.card) k)/A.card := by
      let f := R.card-A.card
      have fits : Z.card≤f := (Finset.card_le_card zX).trans_eq xSize
      have id : f-Z.card+Z.card=f := by omega
      have times := congrArg (fun v=>A.card*v) id
      simp only [Nat.mul_add] at times
      have cancelEdges := cancel (G.edgeCountIn R.toList)
      let q := A.card
      let b := (q-1)*SimpleGraph.turanNumber R.card k+SimpleGraph.turanNumber f k
      have mulBound : q*(G.edgeCountIn R.toList+(f-Z.card))≤q*f+b := by
        simp only [Nat.mul_add]
        dsimp only [b,q,f] at *
        omega
      have final : G.edgeCountIn R.toList+(f-Z.card)≤(A.card*f+b)/A.card := by
        apply (Nat.le_div_iff_mul_le enough).mpr
        simpa only [q,Nat.mul_comm] using mulBound
      rwa [Nat.mul_add_div enough] at final
    have stock :
        G.edgeCountIn R.toList+(R.card-A.card-Z.card)≤(R.card-A.card)+
          (SimpleGraph.turanNumber (R.card-A.card) k+(A.card-1)*(R.card-A.card)) := by
      have fits : Z.card≤R.card-A.card := (Finset.card_le_card zX).trans_eq xSize
      have paid := Nat.mul_le_mul_left (A.card-1) fits
      have id := cancel Z.card
      omega
    have joint := le_min spill stock
    rw [Nat.add_min_add_left] at joint
    have paidRow : G.edgeCountIn (H∪R).toList≤dense k H.card R.card A.card := by
      rw [dense,ite_eq_left (large.trans fitS),turan_eq,turan_eq]
      omega
    have membership : A.card∈Finset.range (R.card+1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card aSub))
    exact paidRow.trans ((Finset.le_sup (f:=dense k H.card R.card) membership).trans (le_max_right _ _))
  · have each (v : Fin n) (hv : v∈R) : (row G H v).card≤1 := by
      by_contra! many
      exact empty ⟨v,Finset.mem_filter.mpr ⟨hv,many⟩⟩
    have cut₁ := Finset.sum_le_sum each
    rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one,←directed_rows] at cut₁
    have each₂ (v : Fin n) (_ : v∈R) : (row G H v).card≤H.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have cut₂ := Finset.sum_le_sum each₂
    rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm R.card,←directed_rows] at cut₂
    have cut := le_min cut₂ cut₁
    apply Nat.le_trans _ (le_max_left _ _)
    rw [turan_eq]
    omega

#print axioms paid
end Erdos556External.C13LightThreeEdgeCut
