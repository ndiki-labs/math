module
import all Erdos556External.CliqueForestMaximal
import all Erdos556External.UniformAlternating

/-! Private #556, Christian Hissibini.
r85 C11-STABLES, "Attaches bleues et chemins rouges".
Used domain m>=2*loss+2: recruit actual maximal forests and physical component
representatives. Their common red-neighbour pools replace the small
blue-neighbourhood classification in this domain. The full two-clique
kernel contradiction and the global stable-set cap remain OPEN.
-/
namespace Erdos556External.CliqueForestRedPools
open Erdos556 CommonNeighbourPools CliqueWitnessForest
set_option autoImplicit false

private theorem three_colours (red green blue a : Fin 3)
    (rg : red≠green) (rb : red≠blue) (gb : green≠blue) :
    a=red ∨ a=green ∨ a=blue := by
  by_contra absent
  have ar : a.val≠red.val := fun eq => absent (Or.inl (Fin.ext eq))
  have ag : a.val≠green.val := fun eq => absent (Or.inr (Or.inl (Fin.ext eq)))
  have ab : a.val≠blue.val := fun eq => absent (Or.inr (Or.inr (Fin.ext eq)))
  have rg' : red.val≠green.val := fun eq => rg (Fin.ext eq)
  have rb' : red.val≠blue.val := fun eq => rb (Fin.ext eq)
  have gb' : green.val≠blue.val := fun eq => gb (Fin.ext eq)
  have ra := red.isLt
  have ga := green.isLt
  have ba := blue.isLt
  have aa := a.isLt
  omega

private theorem degree_cover {N : Nat} (colour : EdgeColouring N)
    (red green blue : Fin 3) (rg : red≠green) (rb : red≠blue) (gb : green≠blue)
    (A : List (Fin N)) (u : Fin N) :
    A.length≤(neighbours A colour red u).length+
      (neighbours A colour blue u).length+(neighbours A colour green u).length := by
  let r := fun x => decide (colour u x=red)
  let b := fun x => decide (colour u x=blue)
  let g := fun x => decide (colour u x=green)
  have covered : A.filter (fun x => r x || (b x || g x))=A := by
    apply List.filter_eq_self.mpr
    intro x _
    rcases three_colours red green blue (colour u x) rg rb gb with hr|hg|hb
    · simp [r,hr]
    · simp [g,hg]
    · simp [b,hb]
  have first := FiniteReserves.filter_or_bound A r (fun x => b x || g x)
  have second := FiniteReserves.filter_or_bound A b g
  rw [covered] at first
  change A.length≤(neighbours A colour red u).length+
    (A.filter (fun x => b x || g x)).length at first
  change (A.filter (fun x => b x || g x)).length≤
    (neighbours A colour blue u).length+(neighbours A colour green u).length at second
  omega

theorem common_red_budget {N : Nat} (colour : EdgeColouring N)
    (red green blue : Fin 3) (rg : red≠green) (rb : red≠blue) (gb : green≠blue)
    (A : List (Fin N)) (u v : Fin N)
    (uBlue : (neighbours A colour blue u).length≤1)
    (vBlue : (neighbours A colour blue v).length≤1) :
    A.length≤(common A colour red u v).length+2+
      (neighbours A colour green u).length+(neighbours A colour green v).length := by
  have first := degree_cover colour red green blue rg rb gb A u
  have last := degree_cover colour red green blue rg rb gb A v
  have joint := degree_intersection A colour red u v
  omega

theorem no_green_count {N : Nat} (colour : EdgeColouring N) (green : Fin 3)
    (A : List (Fin N)) (u : Fin N) (none : ∀ x∈A,colour u x≠green) :
    (neighbours A colour green u).length=0 := by
  have empty : neighbours A colour green u=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    simpa using none x hx
  simp [empty]

/-- The reservoir, its removed witnesses and all pairwise common pools are
recruited from the actual clique. No forest, cap or codegree is supplied. -/
theorem recruit {N m loss : Nat} (enoughOrder : 2*loss+2≤m) (colour : EdgeColouring N)
    (symmetric : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (rg : red≠green) (rb : red≠blue) (gb : green≠blue)
    (C eligible : List (Fin N)) (distinct : C.Nodup)
    (clique : ∀ x∈C,∀ y∈C,x≠y → colour x y=blue)
    (lower : 2*m-loss≤C.length) (upper : C.length≤2*m)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour) :
    ∃ j,∃ F : Forest colour blue C eligible j,∃ A : List (Fin N),
      j≤loss ∧ A.Nodup ∧ A⊆C ∧ A.length+j=C.length ∧ 2*m-2*loss≤A.length ∧
      ∀ u∈eligible,u∉C → u∉F.witnesses →
      ∀ v∈eligible,v∉C → v∉F.witnesses →
        (∀ x∈C,colour u x≠green) → (∀ x∈C,colour v x≠green) →
        m≤(common A colour red u v).length := by
  let gap := 2*m+1-C.length
  have target : C.length+gap=2*m+1 := by omega
  obtain ⟨j,F,A,small,nd,inside,size,blueCap⟩ :=
    CliqueForestMaximal.recruit_representatives colour symmetric blue C eligible distinct clique
      (by omega : 0<gap) (by omega : 3≤C.length+gap)
      (by simpa only [target] using cycleFree)
  have cost : j≤loss := by omega
  have enough : 2*m-2*loss≤A.length := by omega
  refine ⟨j,F,A,cost,nd,inside,size,enough,?_⟩
  intro u hu uOut uFresh v hv vOut vFresh uGreen vGreen
  have first := blueCap u hu uOut uFresh
  have last := blueCap v hv vOut vFresh
  have joint := common_red_budget colour red green blue rg rb gb A u v first last
  have noFirst := no_green_count colour green A u (fun x hx => uGreen x (inside hx))
  have noLast := no_green_count colour green A v (fun x hx => vGreen x (inside hx))
  omega

theorem red_independent {N m : Nat} (positive : 0<m) (colour : EdgeColouring N)
    (symmetric : ∀ x y,colour x y=colour y x) (red : Fin 3)
    (A family : List (Fin N)) (aND : A.Nodup) (familyND : family.Nodup)
    (enough : m+1≤family.length)
    (apart : ∀ u∈family,∀ x∈A,u≠x)
    (commonPools : ∀ u∈family,∀ v∈family,u≠v → m≤(common A colour red u v).length)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour) :
    ∀ u∈family,∀ v∈family,u≠v → colour u v≠red := by
  intro u hu v hv different edge
  exact cycleFree (UniformAlternating.cycle_from_internal_edge positive A family aND familyND
    enough colour symmetric red apart commonPools u v hu hv different edge)

#print axioms Erdos556External.CliqueForestRedPools.recruit
#print axioms Erdos556External.CliqueForestRedPools.red_independent
end Erdos556External.CliqueForestRedPools
