module
import all C13Order45TriangleTwelveMotif
import all C13Order45TuranReturn

/-! Christian Hissibini, private. A vertex outside the high-contact set
can have three neighbours in it only when all three have the exceptional
five-position contact row. That row forbids four-edge paths between its
realizations, which pays for all vertices with three high neighbours. -/
namespace Erdos556External.C13Order46TriangleTwelveIncidence

open RamseyC12 C13PathsOnDisjointSets C13CliqueTenRowLedger
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior)
open C13Order43MotifEmbedding (ModeOf embedding)
open C13Order43MotifPaid (support)
open C13Order49AnchorWindows (contacts)
open C13PartitionEdgeLedger (directed symmetric)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private abbrev V := C13Order43MotifModel.V 1
private def exceptional : List V :=
  ([0,2,10,12,15] : List Nat).map (fun i=>⟨i%16,Nat.mod_lt _ (by decide)⟩)
private abbrev allowed := (priorTuran% C13Order43MotifModel Erdos556External.C13Order43MotifModel.allowed) 1 5

private def routesNine : Array (List Nat) :=
#[
  [],[],[],[],[],[],[0, 13, 14, 12, 11, 10, 9, 8, 7, 6],[0, 13, 15, 14, 12, 11, 10, 9, 8, 7],[],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9],[],[],[],[],[],[],
  [],[],[],[],[],[],[],[1, 0, 13, 14, 12, 11, 10, 9, 8, 7],[1, 0, 13, 15, 14, 12, 11, 10, 9, 8],[],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10],[],[],[],[],[],
  [],[],[],[],[],[],[],[],[2, 1, 0, 13, 14, 12, 11, 10, 9, 8],[2, 1, 0, 13, 15, 14, 12, 11, 10, 9],[],[2, 3, 4, 5, 6, 7, 8, 9, 10, 11],[],[],[],[],
  [],[],[],[],[],[],[],[],[],[3, 2, 1, 0, 13, 14, 12, 11, 10, 9],[3, 2, 1, 0, 13, 15, 14, 12, 11, 10],[],[3, 4, 5, 6, 7, 8, 9, 10, 11, 12],[],[],[],
  [],[],[],[],[],[],[],[],[],[],[4, 3, 2, 1, 0, 13, 14, 12, 11, 10],[4, 3, 2, 1, 0, 13, 15, 14, 12, 11],[],[],[4, 5, 6, 7, 8, 9, 10, 11, 12, 14],[],
  [],[],[],[],[],[],[],[],[],[],[],[5, 4, 3, 2, 1, 0, 13, 14, 12, 11],[5, 4, 3, 2, 1, 0, 13, 15, 14, 12],[5, 6, 7, 8, 9, 10, 11, 12, 14, 13],[],[5, 6, 7, 8, 9, 10, 11, 12, 14, 15],
  [6, 7, 8, 9, 10, 11, 12, 14, 13, 0],[],[],[],[],[],[],[],[],[],[],[],[6, 5, 4, 3, 2, 1, 0, 13, 14, 12],[6, 7, 8, 9, 10, 11, 12, 14, 15, 13],[6, 5, 4, 3, 2, 1, 0, 13, 15, 14],[6, 5, 4, 3, 2, 1, 0, 13, 14, 15],
  [7, 8, 9, 10, 11, 12, 14, 15, 13, 0],[7, 8, 9, 10, 11, 12, 14, 13, 0, 1],[],[],[],[],[],[],[],[],[],[],[],[],[7, 6, 5, 4, 3, 2, 1, 0, 13, 14],[7, 6, 5, 4, 3, 2, 1, 0, 13, 15],
  [],[8, 9, 10, 11, 12, 14, 15, 13, 0, 1],[8, 9, 10, 11, 12, 14, 13, 0, 1, 2],[],[],[],[],[],[],[],[],[],[],[8, 7, 6, 5, 4, 3, 2, 1, 0, 13],[],[],
  [9, 8, 7, 6, 5, 4, 3, 2, 1, 0],[],[9, 10, 11, 12, 14, 15, 13, 0, 1, 2],[9, 10, 11, 12, 14, 13, 0, 1, 2, 3],[],[],[],[],[],[],[],[],[],[],[],[],
  [],[10, 9, 8, 7, 6, 5, 4, 3, 2, 1],[],[10, 11, 12, 14, 15, 13, 0, 1, 2, 3],[10, 11, 12, 14, 13, 0, 1, 2, 3, 4],[],[],[],[],[],[],[],[],[],[],[],
  [],[],[11, 10, 9, 8, 7, 6, 5, 4, 3, 2],[],[11, 12, 14, 15, 13, 0, 1, 2, 3, 4],[11, 12, 14, 13, 0, 1, 2, 3, 4, 5],[],[],[],[],[],[],[],[],[],[],
  [],[],[],[12, 11, 10, 9, 8, 7, 6, 5, 4, 3],[],[12, 14, 15, 13, 0, 1, 2, 3, 4, 5],[12, 14, 13, 0, 1, 2, 3, 4, 5, 6],[],[],[],[],[],[],[],[],[],
  [],[],[],[],[],[13, 14, 12, 11, 10, 9, 8, 7, 6, 5],[13, 15, 14, 12, 11, 10, 9, 8, 7, 6],[],[13, 0, 1, 2, 3, 4, 5, 6, 7, 8],[],[],[],[],[],[],[],
  [],[],[],[],[14, 12, 11, 10, 9, 8, 7, 6, 5, 4],[],[14, 15, 13, 0, 1, 2, 3, 4, 5, 6],[14, 13, 0, 1, 2, 3, 4, 5, 6, 7],[],[],[],[],[],[],[],[],
  [],[],[],[],[],[15, 14, 12, 11, 10, 9, 8, 7, 6, 5],[15, 13, 14, 12, 11, 10, 9, 8, 7, 6],[15, 13, 0, 1, 2, 3, 4, 5, 6, 7],[],[],[],[],[],[],[],[]
]

private def route (k : Fin 2) (a b : V) : List V :=
  (if k=0 then
      if (a.val,b.val)=(2, 10) then [2, 1, 0, 13, 14, 12, 11, 10] else []
    else routesNine[a.val*16+b.val]?.getD []).map (fun i=>⟨i%16,Nat.mod_lt _ (by decide)⟩)

private def go (k : Fin 2) (a b : V) : Bool := !(route k a b).isEmpty

private def Valid (k : Fin 2) (a b : V) : Prop :=
  let w := route k a b
  w.length=2*k.val+8 ∧ w.Nodup ∧ w.getD 0 a=a ∧ w.getD (2*k.val+7) a=b ∧
    ∀ i : Fin (2*k.val+7), C13Order43MotifModel.edge 1 (w.getD i.val a) (w.getD (i.val+1) a)=true

private instance (k : Fin 2) (a b : V) : Decidable (Valid k a b) := by
  unfold Valid
  infer_instance

private theorem checkedPaths : ∀ k : Fin 2,∀ a b : V,go k a b=true→Valid k a b := by decide +kernel

private def hit (k : Fin 2) (A B : List V) : Bool := A.any (fun a=>B.any (go k a))

private def realPath (k : Fin 2) (a b : V) (yes : go k a b=true) :
    (C13Order43MotifModel.graph 1).SimplePath (2*k.val+7) a b := by
  obtain ⟨len,once,first,last,edges⟩ := checkedPaths k a b yes
  let w := route k a b
  refine ⟨fun i=>w.getD i.val a,?_,first,last,edges⟩
  intro i j eq
  have hi : i.val<w.length := by rw [show w.length=2*k.val+8 from len];exact i.isLt
  have hj : j.val<w.length := by rw [show w.length=2*k.val+8 from len];exact j.isLt
  exact Fin.ext ((once.getD_inj hi hj).mp eq)

private theorem checkedTriples : allowed.all (fun A =>
    let linked := allowed.filter (fun B=> !(hit 1 A B))
    linked.all (fun B=> linked.all (fun C=>
      hit 1 B C || decide (A=exceptional ∧ B=exceptional ∧ C=exceptional))))=true := by
  decide +kernel

private theorem checkedFour : hit 0 exceptional exceptional=true := by decide +kernel

private def pick {n : Nat} {G : Graph n} {T : Triangular G} (v : ModeOf T 1) (x : Fin n) :=
  (support v x).take 5

private theorem valid {n : Nat} {G : Graph n} {T : Triangular G} (v : ModeOf T 1)
    {x : Fin n} (hx : x∈exterior T) (fee : 5≤(support v x).length) (avoid : ¬G.ContainsCycle 13) :
    pick v x ∈ allowed := by
  have sub : (pick v x).Sublist (support v x) := List.take_sublist _ _
  exact (priorTuran% C13Order43MotifModel Erdos556External.C13Order43MotifModel.member)
    1 (sub.trans List.filter_sublist) (by simp [pick,fee])
    ((priorTuran% C13Order43MotifPaid Erdos556External.C13Order43MotifPaid.permitted) v hx sub avoid)

private theorem noLink {n : Nat} {G : Graph n} {T : Triangular G} (v : ModeOf T 1)
    (avoid : ¬G.ContainsCycle 13) {q : Nat} (k : Fin 2) (size : (2*k.val+7)+q+2=13)
    {x y : Fin n} (P : On (relation G) q x y (↑(exterior T) : Set (Fin n))) :
    hit k (pick v x) (pick v y)=false := by
  apply Bool.eq_false_of_ne_true
  intro found
  obtain ⟨a,ha,h⟩ := List.any_eq_true.mp found
  obtain ⟨b,hb,link⟩ := List.any_eq_true.mp h
  have contact {z : Fin n} {i : V} (seen : i∈pick v z) :
      G.adj z (embedding v i)=true := (List.mem_filter.mp ((List.take_sublist 5 (support v z)).subset seen)).2
  let core := (priorTuran% C13Order49AnchorWindows Erdos556External.C13Order49AnchorWindows.lift_core)
    G (C13Order43MotifModel.graph 1) (embedding v) (fun e=>C13Order43MotifEmbedding.edges v e)
    (realPath k a b link)
  have apart : Disjoint (Set.range (embedding v)) (↑(exterior T) : Set (Fin n)) :=
    Set.disjoint_left.mpr (fun _ i z=>
      (priorTuran% C13Order43MotifPaid Erdos556External.C13Order43MotifPaid.fresh) v z i)
  let away : On (relation G) q y x (↑(exterior T) : Set (Fin n)) :=
    ⟨P.path.reverse,fun j=>P.contained (Fin.rev j)⟩
  have exactLength : (2*k.val+7)+1+q+1=13 := by omega
  exact avoid (exactLength ▸ closes G (connect core away apart ((relation G).symmetric (contact hb))) (contact ha))

private theorem highTriple {n : Nat} {G : Graph n} {T : Triangular G} (v : ModeOf T 1)
    (avoid : ¬G.ContainsCycle 13) {s x y z : Fin n} (hs : s∈exterior T)
    (hx : x∈exterior T) (hy : y∈exterior T) (hz : z∈exterior T)
    (fx : 5≤(support v x).length) (fy : 5≤(support v y).length) (fz : 5≤(support v z).length)
    (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (sx : (relation G).Adj s x) (sy : (relation G).Adj s y) (sz : (relation G).Adj s z) :
    pick v x=exceptional ∧ pick v y=exceptional ∧ pick v z=exceptional := by
  let A := pick v x
  let B := pick v y
  let C := pick v z
  have compat {a b : Fin n} (ha : a∈exterior T) (hb : b∈exterior T) (ne : a≠b)
      (sa : (relation G).Adj s a) (sb : (relation G).Adj s b) : hit 1 (pick v a) (pick v b)=false :=
    noLink v avoid 1 (by decide)
      ((priorTuran% C13SixMarkedReturnDebits Erdos556External.C13SixMarkedReturnDebits.pathTwo)
        (exterior T) ha hs hb ne ((relation G).symmetric sa) sb)
  have ac := valid v hx fx avoid
  have bc := valid v hy fy avoid
  have cc := valid v hz fz avoid
  have ab' : B∈allowed.filter (fun R=> !(hit 1 A R)) :=
    List.mem_filter.mpr ⟨bc,by simp [A,B,compat hx hy xy sx sy]⟩
  have ac' : C∈allowed.filter (fun R=> !(hit 1 A R)) :=
    List.mem_filter.mpr ⟨cc,by simp [A,C,compat hx hz xz sx sz]⟩
  have table := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp checkedTriples A ac) B ab') C ac'
  rw [show hit 1 B C=false from compat hy hz yz sy sz,Bool.false_or] at table
  exact of_decide_eq_true table

theorem edges_le {n : Nat} {G : Graph n} {T : Triangular G} (v : ModeOf T 1)
    (avoid : ¬G.ContainsCycle 13) :
    let W := exterior T
    let H := W.filter (fun z=>5≤(support v z).length)
    let R := W \ H
    directed G H R≤H.card+2*R.card := by
  classical
  intro W H R
  let C := R.filter (fun z=>3≤(row G H z).card)
  let L := R \ C
  have hSub : H⊆W := Finset.filter_subset _ _
  have rSub : R⊆W := Finset.sdiff_subset
  have cSub : C⊆R := Finset.filter_subset _ _
  have rh : Disjoint H R := Finset.disjoint_left.mpr (fun _ h r=>(Finset.mem_sdiff.mp r).2 h)
  have cl : Disjoint C L := Finset.disjoint_left.mpr (fun _ h r=>(Finset.mem_sdiff.mp r).2 h)
  have cover : C∪L=R := Finset.union_sdiff_of_subset cSub
  have rowH {s x : Fin n} (near : x∈row G H s) : x∈H := (Finset.mem_filter.mp near).1
  have rowE {s x : Fin n} (near : x∈row G H s) : (relation G).Adj s x := (Finset.mem_filter.mp near).2
  have stock {s : Fin n} (hs : s∈C) : 3≤(row G H s).card := (Finset.mem_filter.mp hs).2
  have kind {s x : Fin n} (hs : s∈C) (near : x∈row G H s) : pick v x=exceptional := by
    let X := row G H s
    have hY : 2≤(X.erase x).card := by rw [Finset.card_erase_of_mem near];have := stock hs;omega
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0<(X.erase x).card by omega)
    have hZ : 0<((X.erase x).erase y).card := by
      rw [Finset.card_erase_of_mem hy]
      omega
    obtain ⟨z,hz⟩ := Finset.card_pos.mp hZ
    obtain ⟨yx,yHere⟩ := Finset.mem_erase.mp hy
    obtain ⟨zy,zHere⟩ := Finset.mem_erase.mp hz
    obtain ⟨zx,zNear⟩ := Finset.mem_erase.mp zHere
    exact (highTriple v avoid (rSub (cSub hs)) (hSub (rowH near)) (hSub (rowH yHere)) (hSub (rowH zNear))
      (Finset.mem_filter.mp (rowH near)).2 (Finset.mem_filter.mp (rowH yHere)).2
      (Finset.mem_filter.mp (rowH zNear)).2 yx.symm zx.symm zy.symm (rowE near) (rowE yHere)
      (rowE zNear)).1
  have once (z : Fin n) (hz : z∈H) : (row G C z).card≤1 := by
    apply Finset.card_le_one.mpr
    intro s hs t ht
    by_contra diff
    obtain ⟨sC,zs⟩ := Finset.mem_filter.mp hs
    obtain ⟨tC,zt⟩ := Finset.mem_filter.mp ht
    have zS : z∈row G H s := Finset.mem_filter.mpr ⟨hz,(relation G).symmetric zs⟩
    have zT : z∈row G H t := Finset.mem_filter.mpr ⟨hz,(relation G).symmetric zt⟩
    let S := row G H s
    let U := row G H t
    have sPos : 0<(S.erase z).card := by rw [Finset.card_erase_of_mem zS];have := stock sC;omega
    obtain ⟨x,xS⟩ := Finset.card_pos.mp sPos
    obtain ⟨xz,xNear⟩ := Finset.mem_erase.mp xS
    have tPos : 0<((U.erase z).erase x).card := by
      have remain : 2≤(U.erase z).card := by
        rw [Finset.card_erase_of_mem zT]
        have := stock tC
        omega
      by_cases seen : x∈U.erase z
      · rw [Finset.card_erase_of_mem seen]
        omega
      rw [Finset.erase_eq_of_notMem seen]
      omega
    obtain ⟨y,yT⟩ := Finset.card_pos.mp tPos
    obtain ⟨yx,yAfter⟩ := Finset.mem_erase.mp yT
    obtain ⟨yz,yNear⟩ := Finset.mem_erase.mp yAfter
    have disj {a b : Fin n} (ha : a∈H) (hb : b∈C) : a≠b :=
      fun eq=>Finset.disjoint_left.mp rh (eq ▸ ha) (cSub hb)
    have xs := disj (rowH xNear) sC
    have xt := disj (rowH xNear) tC
    have ys := disj (rowH yNear) sC
    have yt := disj (rowH yNear) tC
    have azs := disj hz sC
    have azt := disj hz tC
    have reverseDiff : t≠s := fun eq=>diff eq.symm
    let vertices : Fin 5 → Fin n := ![x,s,z,t,y]
    have distinct : Function.Injective vertices := by
      intro i j eq
      fin_cases i <;> fin_cases j <;>
        simp [vertices,xz,xz.symm,yx,yx.symm,yz,yz.symm,xs,xs.symm,xt,xt.symm,ys,ys.symm,
          yt,yt.symm,azs,azs.symm,azt,azt.symm,diff,reverseDiff] at eq <;> rfl
    let P : On (relation G) 4 x y (↑(exterior T) : Set (Fin n)) :=
      ⟨⟨vertices,distinct,rfl,rfl,by
        intro i
        fin_cases i
        · exact (relation G).symmetric (rowE xNear)
        · exact (relation G).symmetric zs
        · exact zt
        · exact rowE yNear⟩,by
          intro i
          fin_cases i
          · exact hSub (rowH xNear)
          · exact rSub (cSub sC)
          · exact hSub hz
          · exact rSub (cSub tC)
          · exact hSub (rowH yNear)⟩
    have denied := noLink v avoid 0 (by decide) P
    rw [kind sC xNear,kind tC yNear,checkedFour] at denied
    contradiction
  have edited := Finset.sum_le_sum once
  rw [←directed_rows,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at edited
  have low (z : Fin n) (hz : z∈L) : (row G H z).card≤2 := by
    obtain ⟨inside,small⟩ := Finset.mem_sdiff.mp hz
    by_contra! more
    exact small (Finset.mem_filter.mpr ⟨inside,more⟩)
  have lowSum := Finset.sum_le_sum low
  rw [←directed_rows,Finset.sum_const,Nat.nsmul_eq_mul] at lowSum
  have lLimit : L.card≤R.card := Finset.card_le_card Finset.sdiff_subset
  rw [symmetric G H R,←cover,directed_rows,Finset.sum_union cl,←directed_rows,←directed_rows,
    symmetric G C H]
  rw [cover]
  omega

#print axioms edges_le
end Erdos556External.C13Order46TriangleTwelveIncidence
