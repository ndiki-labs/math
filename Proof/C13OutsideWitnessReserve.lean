module
import all C13TwelveVertexBlock

/-! Christian Hissibini, private. An exterior near-clique and the
bipartite block provide eleven witnesses with no blue edges to the
physical shores once their possible common vertex has been removed. -/
namespace Erdos556External.C13OutsideWitnessReserve

open RamseyC9 C13PathBlockDecomposition C13TwelveVertexBlock C13LongChordHole
set_option autoImplicit false

private theorem card_le_one {α : Type*} (D : Finset α)
    (only : ∀ x∈D,∀ y∈D,x=y) : D.card≤1 := by
  by_contra! over
  obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp over
  exact ne (only x hx y hy)

private theorem edge_if {n : Nat} {G : Graph n} {C : VertexSubset n} (N : Near G C)
    {x y : Fin n} (hx : x∈points C) (hy : y∈points C) (ne : x≠y)
    (clear : x≠N.missingA ∧ x≠N.missingB) : G.Adj x y := by
  apply N.all_other x hx y hy ne
  rintro (⟨a,_⟩|⟨_,b⟩)
  · exact clear.1 a.symm
  exact clear.2 b.symm

private theorem nonedge_unique {n : Nat} {G : Graph n} {C : VertexSubset n} (N : Near G C)
    {x y z : Fin n} (hx : x∈points C) (hy : y∈points C) (hz : z∈points C)
    (xy : x≠y) (xz : x≠z) (notY : ¬G.Adj x y) (notZ : ¬G.Adj x z) : y=z := by
  have miss (w : Fin n) (hw : w∈points C) (ne : x≠w) (absent : ¬G.Adj x w) :
      isEdge N.missingA N.missingB x w := by
    by_contra h
    exact absent (N.all_other x hx w hw ne h)
  rcases miss y hy xy notY with ⟨h,j⟩|⟨h,j⟩ <;> rcases miss z hz xz notZ with ⟨p,q⟩|⟨p,q⟩
  · exact j.symm.trans q
  · exact (xy (q.symm.trans j)).elim
  · exact (xy (p.symm.trans h)).elim
  exact h.symm.trans p

private theorem unused {n : Nat} (D : Finset (Fin n)) (big : 2<D.card) (a b : Fin n) :
    ∃ z∈D,z≠a ∧ z≠b := by
  classical
  by_contra! every
  have sub : D⊆{a,b} := fun x hx=>by
    by_cases isA : x=a
    · simp [isA]
    have isB : x=b := every x hx isA
    simp [isB]
  have upper := Finset.card_le_card sub
  by_cases eq : a=b <;> simp [eq] at upper <;> omega

private theorem atMostOne {n : Nat} {G : Graph n} (D : G.BlockDecomposition)
    (B : VertexSubset n) (picked : B∈D.blocks) {u x y : Fin n}
    (out : u∉points B) (hx : x∈points B) (hy : y∈points B)
    (one : G.Adj u x) (two : G.Adj u y) : x=y := by
  obtain ⟨i,rfl⟩ := fromBlock B hx
  obtain ⟨j,rfl⟩ := fromBlock B hy
  exact congrArg B.vertex (D.outside_attachment B picked u (fresh B out) i j one two)

theorem smallIntersection (G : Graph 49) (D : G.BlockDecomposition)
    (B C : VertexSubset 49) (picked : B∈D.blocks) (bip : (G.induced B.vertex).Bipartite)
    (order : C.order=12) (N : Near G C) : (points C∩points B).card≤1 := by
  classical
  let I := points C∩points B
  let X := points C\points B
  have total : I.card+X.card=12 := by
    exact (Finset.card_inter_add_card_sdiff (points C) (points B)).trans ((pointCount C).trans order)
  obtain ⟨part,proper⟩ := bip
  have out : X.Nonempty := by
    by_contra none
    have all : points C⊆points B := by
      intro x hx
      by_contra c
      exact none ⟨x,Finset.mem_sdiff.mpr ⟨hx,c⟩⟩
    let core := (points C).filter (fun x=>x≠N.missingA ∧ x≠N.missingB)
    have many : 3≤core.card := by
      have bad : ((points C).filter (fun x=>¬(x≠N.missingA ∧ x≠N.missingB)))⊆{N.missingA,N.missingB} := by
        intro x hx
        have h := (Finset.mem_filter.mp hx).2
        rw [Finset.mem_insert,Finset.mem_singleton]
        by_cases first : x=N.missingA
        · exact Or.inl first
        exact Or.inr (Classical.byContradiction (fun second=>h ⟨first,second⟩))
      have cap := Finset.card_le_card bad
      have room : ({N.missingA,N.missingB} : Finset (Fin 49)).card≤2 := by
        by_cases eq : N.missingA=N.missingB <;> simp [eq]
      have count := Finset.card_filter_add_card_filter_not (s:=points C)
        (p:=fun x=>x≠N.missingA ∧ x≠N.missingB)
      rw [pointCount C,order] at count
      change core.card+_ =12 at count
      omega
    obtain ⟨f,onCore⟩ := C13MixedBridgeLayouts.select core many
    have lab (i : Fin 3) : ∃ t,B.vertex t=f i := fromBlock B (all (Finset.mem_filter.mp (onCore i)).1)
    let t (i : Fin 3) := Classical.choose (lab i)
    have label (i : Fin 3) : B.vertex (t i)=f i := Classical.choose_spec (lab i)
    have ed (i j : Fin 3) (ne : i≠j) : part (t i)≠part (t j) := by
      apply proper
      change G.Adj (B.vertex (t i)) (B.vertex (t j))
      rw [label,label]
      exact edge_if N (Finset.mem_filter.mp (onCore i)).1 (Finset.mem_filter.mp (onCore j)).1
        (fun eq=>ne (f.injective eq)) (Finset.mem_filter.mp (onCore i)).2
    have inj : Function.Injective (part∘t) := fun i j eq=>Classical.byContradiction (fun ne=>ed i j ne eq)
    have impossible := Fintype.card_le_of_injective (part∘t) inj
    simp at impossible
  obtain ⟨x,hx⟩ := out
  obtain ⟨xc,xb⟩ := Finset.mem_sdiff.mp hx
  let adjacent := I.filter (G.Adj x)
  let nonadjacent := I.filter (fun u=>¬G.Adj x u)
  have one : adjacent.card≤1 := card_le_one adjacent (by
    intro u hu v hv
    obtain ⟨ui,xu⟩ := Finset.mem_filter.mp hu
    obtain ⟨vi,xv⟩ := Finset.mem_filter.mp hv
    exact atMostOne D B picked xb (Finset.mem_inter.mp ui).2 (Finset.mem_inter.mp vi).2 xu xv)
  have two : nonadjacent.card≤1 := card_le_one nonadjacent (by
    intro u hu v hv
    obtain ⟨ui,xu⟩ := Finset.mem_filter.mp hu
    obtain ⟨vi,xv⟩ := Finset.mem_filter.mp hv
    obtain ⟨uc,ub⟩ := Finset.mem_inter.mp ui
    obtain ⟨vc,vb⟩ := Finset.mem_inter.mp vi
    exact nonedge_unique N xc uc vc (fun eq=>xb (eq.symm ▸ ub)) (fun eq=>xb (eq.symm ▸ vb)) xu xv)
  have split : adjacent.card+nonadjacent.card=I.card := Finset.card_filter_add_card_filter_not ..
  obtain ⟨z,hz,zA,zB⟩ := unused X (by omega) N.missingA N.missingB
  obtain ⟨zc,zb⟩ := Finset.mem_sdiff.mp hz
  apply card_le_one I
  intro u hu v hv
  obtain ⟨uc,ub⟩ := Finset.mem_inter.mp hu
  obtain ⟨vc,vb⟩ := Finset.mem_inter.mp hv
  exact atMostOne D B picked zb ub vb
    (edge_if N zc uc (fun eq=>zb (eq.symm ▸ ub)) ⟨zA,zB⟩)
    (edge_if N zc vc (fun eq=>zb (eq.symm ▸ vb)) ⟨zA,zB⟩)

structure Reserve {n : Nat} (G : Graph n) (B C : VertexSubset n) where
  witnesses : Finset (Fin n)
  count : witnesses.card=11
  outside : witnesses⊆points C\points B
  free : ∀ w∈witnesses,∀ x∈points B\points C,¬G.Adj w x

theorem chooseReserve (G : Graph 49) (D : Blocks G) (B C : VertexSubset 49)
    (pickedB : B∈D.decomposition.blocks) (pickedC : C∈D.decomposition.blocks)
    (order : C.order=12) (N : Near G C) (overlap : (points C∩points B).card≤1) :
    Nonempty (Reserve G B C) := by
  classical
  let X := points C\points B
  have total : (points C∩points B).card+X.card=12 := by
    exact (Finset.card_inter_add_card_sdiff (points C) (points B)).trans ((pointCount C).trans order)
  by_cases meets : (points C∩points B).Nonempty
  · obtain ⟨z,hz⟩ := meets
    obtain ⟨zc,zb⟩ := Finset.mem_inter.mp hz
    have xSize : X.card=11 := by
      have positive := Finset.card_pos.mpr (show (points C∩points B).Nonempty from ⟨z,hz⟩)
      omega
    refine ⟨⟨X,xSize,Finset.Subset.refl _,?_⟩⟩
    intro w hw x hx edge
    obtain ⟨wc,wb⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨xb,xc⟩ := Finset.mem_sdiff.mp hx
    have zx : z≠x := fun eq=>xc (eq ▸ zc)
    by_cases zw : G.Adj z w
    · exact zx (atMostOne D.decomposition B pickedB wb zb xb (G.symmetric zw) edge)
    obtain ⟨u,hu,uN,uM⟩ := unused X (by omega) N.missingA N.missingB
    obtain ⟨uc,ub⟩ := Finset.mem_sdiff.mp hu
    have uz : u≠z := fun eq=>ub (eq.symm ▸ zb)
    have uw : u≠w := by
      intro eq
      have edge := G.symmetric (edge_if N uc zc uz ⟨uN,uM⟩)
      exact zw (eq ▸ edge)
    have xu : x≠u := fun eq=>ub (eq ▸ xb)
    have xw : x≠w := fun eq=>wb (eq ▸ xb)
    have zwNe : z≠w := fun eq=>wb (eq ▸ zb)
    exact noEarList (D.sealed B pickedB) zb xb zx [u,w] (by simp)
      (by intro v hv;rcases List.mem_cons.mp hv with rfl|hv
          · exact ub
          exact (List.mem_singleton.mp hv).symm ▸ wb)
      ⟨by simp [uz.symm,uw,xu.symm,xw.symm,zx,zwNe],
        .cons (G.symmetric (edge_if N uc zc uz ⟨uN,uM⟩)) (.cons (edge_if N uc wc uw ⟨uN,uM⟩) (.cons edge (.single _)))⟩
  have allOutside : ∀ x∈points C,x∉points B :=
    fun x hc hb=>meets ⟨x,Finset.mem_inter.mpr ⟨hc,hb⟩⟩
  let dirty := (points C).filter (fun w=>∃ x∈points B,G.Adj w x)
  have dirtyCap : dirty.card≤1 := by
    apply card_le_one dirty
    intro u hu v hv
    obtain ⟨uc,x,xb,ux⟩ := Finset.mem_filter.mp hu
    obtain ⟨vc,y,yb,vy⟩ := Finset.mem_filter.mp hv
    by_contra different
    have xy : x≠y := by
      intro eq
      have out : x∉points C := fun hc=>allOutside x hc xb
      exact different (atMostOne D.decomposition C pickedC out uc vc (G.symmetric ux)
        (by rw [eq];exact G.symmetric vy))
    have ub := allOutside u uc
    have vb := allOutside v vc
    have xu : x≠u := fun eq=>ub (eq ▸ xb)
    have xv : x≠v := fun eq=>vb (eq ▸ xb)
    have yu : y≠u := fun eq=>ub (eq ▸ yb)
    have yv : y≠v := fun eq=>vb (eq ▸ yb)
    by_cases e : G.Adj u v
    · exact noEarList (D.sealed B pickedB) xb yb xy [u,v] (by simp)
        (by intro w hw;rcases List.mem_cons.mp hw with rfl|hw
            · exact ub
            exact (List.mem_singleton.mp hw).symm ▸ vb)
        ⟨by simp [xu,xv,xy,different,yu.symm,yv.symm],
          .cons (G.symmetric ux) (.cons e (.cons vy (.single _)))⟩
    obtain ⟨t,tc,tA,tB⟩ := unused (points C) (by rw [pointCount C,order];decide) N.missingA N.missingB
    have tu : t≠u := fun eq=>e (edge_if N uc vc different ⟨eq ▸ tA,eq ▸ tB⟩)
    have tv : t≠v := fun eq=>e (G.symmetric (edge_if N vc uc (Ne.symm different) ⟨eq ▸ tA,eq ▸ tB⟩))
    have tb := allOutside t tc
    have xt : x≠t := fun eq=>tb (eq ▸ xb)
    have yt : y≠t := fun eq=>tb (eq ▸ yb)
    exact noEarList (D.sealed B pickedB) xb yb xy [u,t,v] (by simp)
        (by intro w hw;rcases List.mem_cons.mp hw with rfl|hw
            · exact ub
            rcases List.mem_cons.mp hw with rfl|hw
            · exact tb
            exact (List.mem_singleton.mp hw).symm ▸ vb)
        ⟨by simp [xu,xv,xt,xy,tu.symm,tv,different,yu.symm,yv.symm,yt.symm],
          .cons (G.symmetric ux) (.cons (G.symmetric (edge_if N tc uc tu ⟨tA,tB⟩))
            (.cons (edge_if N tc vc tv ⟨tA,tB⟩) (.cons vy (.single _))))⟩
  let clean := points C\dirty
  have cleanSize : 11≤clean.card := by
    change 11≤(points C\dirty).card
    rw [Finset.card_sdiff_of_subset (show dirty⊆points C from Finset.filter_subset ..),pointCount C,order]
    omega
  obtain ⟨W,inside,size⟩ := Finset.exists_subset_card_eq cleanSize
  refine ⟨⟨W,size,?_,?_⟩⟩
  · intro w hw
    have found := (Finset.mem_sdiff.mp (inside hw)).1
    exact Finset.mem_sdiff.mpr ⟨found,allOutside w found⟩
  intro w hw x hx edge
  obtain ⟨wc,wd⟩ := Finset.mem_sdiff.mp (inside hw)
  exact wd (Finset.mem_filter.mpr ⟨wc,⟨x,(Finset.mem_sdiff.mp hx).1,edge⟩⟩)

#print axioms smallIntersection
#print axioms chooseReserve
end Erdos556External.C13OutsideWitnessReserve
