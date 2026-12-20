import Mathlib

open Matrix Finset
open scoped BigOperators
namespace ContextualityStudy

def realTable : Fin 48 → Fin 3 → ℤ :=
  ![![(-1), (-1), (-1)], ![(-1), (-1), 0], ![(-1), (-1), 0], ![(-1), (-1), 1], ![(-1), (-1), (-1)], ![(-1), (-1), (-1)], ![(-1), (-1), 1], ![(-1), (-1), 1], ![(-1), (-1), (-1)], ![(-1), (-1), 0], ![(-1), (-1), 0], ![(-1), (-1), 1], ![(-1), 0, (-1)], ![(-1), 0, (-1)], ![(-1), 0, 1], ![(-1), 0, 1], ![(-1), 0, (-1)], ![(-1), 0, (-1)], ![(-1), 0, 1], ![(-1), 0, 1], ![(-1), 1, (-1)], ![(-1), 1, 0], ![(-1), 1, 0], ![(-1), 1, 1], ![(-1), 1, (-1)], ![(-1), 1, (-1)], ![(-1), 1, 1], ![(-1), 1, 1], ![(-1), 1, (-1)], ![(-1), 1, 0], ![(-1), 1, 0], ![(-1), 1, 1], ![(-1), (-1), (-1)], ![(-1), (-1), (-1)], ![(-1), (-1), 1], ![(-1), (-1), 1], ![(-1), (-1), (-1)], ![(-1), (-1), (-1)], ![(-1), (-1), 1], ![(-1), (-1), 1], ![(-1), 1, (-1)], ![(-1), 1, (-1)], ![(-1), 1, 1], ![(-1), 1, 1], ![(-1), 1, (-1)], ![(-1), 1, (-1)], ![(-1), 1, 1], ![(-1), 1, 1]]

def imagTable : Fin 48 → Fin 3 → ℤ :=
  ![![(-1), (-1), 0], ![(-1), (-1), (-1)], ![(-1), (-1), 1], ![(-1), (-1), 0], ![(-1), 0, (-1)], ![(-1), 0, 1], ![(-1), 0, (-1)], ![(-1), 0, 1], ![(-1), 1, 0], ![(-1), 1, (-1)], ![(-1), 1, 1], ![(-1), 1, 0], ![(-1), (-1), (-1)], ![(-1), (-1), 1], ![(-1), (-1), (-1)], ![(-1), (-1), 1], ![(-1), 1, (-1)], ![(-1), 1, 1], ![(-1), 1, (-1)], ![(-1), 1, 1], ![(-1), (-1), 0], ![(-1), (-1), (-1)], ![(-1), (-1), 1], ![(-1), (-1), 0], ![(-1), 0, (-1)], ![(-1), 0, 1], ![(-1), 0, (-1)], ![(-1), 0, 1], ![(-1), 1, 0], ![(-1), 1, (-1)], ![(-1), 1, 1], ![(-1), 1, 0], ![0, (-1), (-1)], ![0, (-1), 1], ![0, (-1), (-1)], ![0, (-1), 1], ![0, 1, (-1)], ![0, 1, 1], ![0, 1, (-1)], ![0, 1, 1], ![0, (-1), (-1)], ![0, (-1), 1], ![0, (-1), (-1)], ![0, (-1), 1], ![0, 1, (-1)], ![0, 1, 1], ![0, 1, (-1)], ![0, 1, 1]]

def padContext : Fin 32 → Fin 3 → Fin 48 :=
  ![![0, 18, 43], ![0, 27, 44], ![1, 19, 41], ![1, 25, 46], ![2, 16, 42], ![2, 26, 45], ![3, 17, 40], ![3, 24, 47], ![4, 22, 46], ![4, 31, 35], ![5, 23, 44], ![5, 29, 34], ![6, 20, 47], ![6, 30, 33], ![7, 21, 45], ![7, 28, 32], ![8, 15, 40], ![8, 26, 35], ![9, 13, 42], ![9, 27, 33], ![10, 14, 41], ![10, 24, 34], ![11, 12, 43], ![11, 25, 32], ![12, 30, 38], ![13, 31, 36], ![14, 28, 39], ![15, 29, 37], ![16, 23, 39], ![17, 21, 38], ![18, 22, 37], ![19, 20, 36]]

def intNorm (i : Fin 48) : ℤ := ∑ k : Fin 3, (realTable i k^2+imagTable i k^2)

def intRealDot (a b : Fin 48) : ℤ :=
  ∑ k : Fin 3, (realTable a k*realTable b k+imagTable a k*imagTable b k)

def intImagDot (a b : Fin 48) : ℤ :=
  ∑ k : Fin 3, (realTable a k*imagTable b k-imagTable a k*realTable b k)

lemma pad_norm_0 : 0 < intNorm (0 : Fin 48) := by decide
lemma pad_norm_1 : 0 < intNorm (1 : Fin 48) := by decide
lemma pad_norm_2 : 0 < intNorm (2 : Fin 48) := by decide
lemma pad_norm_3 : 0 < intNorm (3 : Fin 48) := by decide
lemma pad_norm_4 : 0 < intNorm (4 : Fin 48) := by decide
lemma pad_norm_5 : 0 < intNorm (5 : Fin 48) := by decide
lemma pad_norm_6 : 0 < intNorm (6 : Fin 48) := by decide
lemma pad_norm_7 : 0 < intNorm (7 : Fin 48) := by decide
lemma pad_norm_8 : 0 < intNorm (8 : Fin 48) := by decide
lemma pad_norm_9 : 0 < intNorm (9 : Fin 48) := by decide
lemma pad_norm_10 : 0 < intNorm (10 : Fin 48) := by decide
lemma pad_norm_11 : 0 < intNorm (11 : Fin 48) := by decide
lemma pad_norm_12 : 0 < intNorm (12 : Fin 48) := by decide
lemma pad_norm_13 : 0 < intNorm (13 : Fin 48) := by decide
lemma pad_norm_14 : 0 < intNorm (14 : Fin 48) := by decide
lemma pad_norm_15 : 0 < intNorm (15 : Fin 48) := by decide
lemma pad_norm_16 : 0 < intNorm (16 : Fin 48) := by decide
lemma pad_norm_17 : 0 < intNorm (17 : Fin 48) := by decide
lemma pad_norm_18 : 0 < intNorm (18 : Fin 48) := by decide
lemma pad_norm_19 : 0 < intNorm (19 : Fin 48) := by decide
lemma pad_norm_20 : 0 < intNorm (20 : Fin 48) := by decide
lemma pad_norm_21 : 0 < intNorm (21 : Fin 48) := by decide
lemma pad_norm_22 : 0 < intNorm (22 : Fin 48) := by decide
lemma pad_norm_23 : 0 < intNorm (23 : Fin 48) := by decide
lemma pad_norm_24 : 0 < intNorm (24 : Fin 48) := by decide
lemma pad_norm_25 : 0 < intNorm (25 : Fin 48) := by decide
lemma pad_norm_26 : 0 < intNorm (26 : Fin 48) := by decide
lemma pad_norm_27 : 0 < intNorm (27 : Fin 48) := by decide
lemma pad_norm_28 : 0 < intNorm (28 : Fin 48) := by decide
lemma pad_norm_29 : 0 < intNorm (29 : Fin 48) := by decide
lemma pad_norm_30 : 0 < intNorm (30 : Fin 48) := by decide
lemma pad_norm_31 : 0 < intNorm (31 : Fin 48) := by decide
lemma pad_norm_32 : 0 < intNorm (32 : Fin 48) := by decide
lemma pad_norm_33 : 0 < intNorm (33 : Fin 48) := by decide
lemma pad_norm_34 : 0 < intNorm (34 : Fin 48) := by decide
lemma pad_norm_35 : 0 < intNorm (35 : Fin 48) := by decide
lemma pad_norm_36 : 0 < intNorm (36 : Fin 48) := by decide
lemma pad_norm_37 : 0 < intNorm (37 : Fin 48) := by decide
lemma pad_norm_38 : 0 < intNorm (38 : Fin 48) := by decide
lemma pad_norm_39 : 0 < intNorm (39 : Fin 48) := by decide
lemma pad_norm_40 : 0 < intNorm (40 : Fin 48) := by decide
lemma pad_norm_41 : 0 < intNorm (41 : Fin 48) := by decide
lemma pad_norm_42 : 0 < intNorm (42 : Fin 48) := by decide
lemma pad_norm_43 : 0 < intNorm (43 : Fin 48) := by decide
lemma pad_norm_44 : 0 < intNorm (44 : Fin 48) := by decide
lemma pad_norm_45 : 0 < intNorm (45 : Fin 48) := by decide
lemma pad_norm_46 : 0 < intNorm (46 : Fin 48) := by decide
lemma pad_norm_47 : 0 < intNorm (47 : Fin 48) := by decide
lemma pad_norm : ∀ a,0 < intNorm a := by
  intro a
  fin_cases a
  · exact pad_norm_0
  · exact pad_norm_1
  · exact pad_norm_2
  · exact pad_norm_3
  · exact pad_norm_4
  · exact pad_norm_5
  · exact pad_norm_6
  · exact pad_norm_7
  · exact pad_norm_8
  · exact pad_norm_9
  · exact pad_norm_10
  · exact pad_norm_11
  · exact pad_norm_12
  · exact pad_norm_13
  · exact pad_norm_14
  · exact pad_norm_15
  · exact pad_norm_16
  · exact pad_norm_17
  · exact pad_norm_18
  · exact pad_norm_19
  · exact pad_norm_20
  · exact pad_norm_21
  · exact pad_norm_22
  · exact pad_norm_23
  · exact pad_norm_24
  · exact pad_norm_25
  · exact pad_norm_26
  · exact pad_norm_27
  · exact pad_norm_28
  · exact pad_norm_29
  · exact pad_norm_30
  · exact pad_norm_31
  · exact pad_norm_32
  · exact pad_norm_33
  · exact pad_norm_34
  · exact pad_norm_35
  · exact pad_norm_36
  · exact pad_norm_37
  · exact pad_norm_38
  · exact pad_norm_39
  · exact pad_norm_40
  · exact pad_norm_41
  · exact pad_norm_42
  · exact pad_norm_43
  · exact pad_norm_44
  · exact pad_norm_45
  · exact pad_norm_46
  · exact pad_norm_47

lemma pad_dot_0 : ∀ i j, i≠j → intRealDot (padContext (0 : Fin 32) i) (padContext 0 j)=0 ∧ intImagDot (padContext 0 i) (padContext 0 j)=0 := by decide
lemma pad_dot_1 : ∀ i j, i≠j → intRealDot (padContext (1 : Fin 32) i) (padContext 1 j)=0 ∧ intImagDot (padContext 1 i) (padContext 1 j)=0 := by decide
lemma pad_dot_2 : ∀ i j, i≠j → intRealDot (padContext (2 : Fin 32) i) (padContext 2 j)=0 ∧ intImagDot (padContext 2 i) (padContext 2 j)=0 := by decide
lemma pad_dot_3 : ∀ i j, i≠j → intRealDot (padContext (3 : Fin 32) i) (padContext 3 j)=0 ∧ intImagDot (padContext 3 i) (padContext 3 j)=0 := by decide
lemma pad_dot_4 : ∀ i j, i≠j → intRealDot (padContext (4 : Fin 32) i) (padContext 4 j)=0 ∧ intImagDot (padContext 4 i) (padContext 4 j)=0 := by decide
lemma pad_dot_5 : ∀ i j, i≠j → intRealDot (padContext (5 : Fin 32) i) (padContext 5 j)=0 ∧ intImagDot (padContext 5 i) (padContext 5 j)=0 := by decide
lemma pad_dot_6 : ∀ i j, i≠j → intRealDot (padContext (6 : Fin 32) i) (padContext 6 j)=0 ∧ intImagDot (padContext 6 i) (padContext 6 j)=0 := by decide
lemma pad_dot_7 : ∀ i j, i≠j → intRealDot (padContext (7 : Fin 32) i) (padContext 7 j)=0 ∧ intImagDot (padContext 7 i) (padContext 7 j)=0 := by decide
lemma pad_dot_8 : ∀ i j, i≠j → intRealDot (padContext (8 : Fin 32) i) (padContext 8 j)=0 ∧ intImagDot (padContext 8 i) (padContext 8 j)=0 := by decide
lemma pad_dot_9 : ∀ i j, i≠j → intRealDot (padContext (9 : Fin 32) i) (padContext 9 j)=0 ∧ intImagDot (padContext 9 i) (padContext 9 j)=0 := by decide
lemma pad_dot_10 : ∀ i j, i≠j → intRealDot (padContext (10 : Fin 32) i) (padContext 10 j)=0 ∧ intImagDot (padContext 10 i) (padContext 10 j)=0 := by decide
lemma pad_dot_11 : ∀ i j, i≠j → intRealDot (padContext (11 : Fin 32) i) (padContext 11 j)=0 ∧ intImagDot (padContext 11 i) (padContext 11 j)=0 := by decide
lemma pad_dot_12 : ∀ i j, i≠j → intRealDot (padContext (12 : Fin 32) i) (padContext 12 j)=0 ∧ intImagDot (padContext 12 i) (padContext 12 j)=0 := by decide
lemma pad_dot_13 : ∀ i j, i≠j → intRealDot (padContext (13 : Fin 32) i) (padContext 13 j)=0 ∧ intImagDot (padContext 13 i) (padContext 13 j)=0 := by decide
lemma pad_dot_14 : ∀ i j, i≠j → intRealDot (padContext (14 : Fin 32) i) (padContext 14 j)=0 ∧ intImagDot (padContext 14 i) (padContext 14 j)=0 := by decide
lemma pad_dot_15 : ∀ i j, i≠j → intRealDot (padContext (15 : Fin 32) i) (padContext 15 j)=0 ∧ intImagDot (padContext 15 i) (padContext 15 j)=0 := by decide
lemma pad_dot_16 : ∀ i j, i≠j → intRealDot (padContext (16 : Fin 32) i) (padContext 16 j)=0 ∧ intImagDot (padContext 16 i) (padContext 16 j)=0 := by decide
lemma pad_dot_17 : ∀ i j, i≠j → intRealDot (padContext (17 : Fin 32) i) (padContext 17 j)=0 ∧ intImagDot (padContext 17 i) (padContext 17 j)=0 := by decide
lemma pad_dot_18 : ∀ i j, i≠j → intRealDot (padContext (18 : Fin 32) i) (padContext 18 j)=0 ∧ intImagDot (padContext 18 i) (padContext 18 j)=0 := by decide
lemma pad_dot_19 : ∀ i j, i≠j → intRealDot (padContext (19 : Fin 32) i) (padContext 19 j)=0 ∧ intImagDot (padContext 19 i) (padContext 19 j)=0 := by decide
lemma pad_dot_20 : ∀ i j, i≠j → intRealDot (padContext (20 : Fin 32) i) (padContext 20 j)=0 ∧ intImagDot (padContext 20 i) (padContext 20 j)=0 := by decide
lemma pad_dot_21 : ∀ i j, i≠j → intRealDot (padContext (21 : Fin 32) i) (padContext 21 j)=0 ∧ intImagDot (padContext 21 i) (padContext 21 j)=0 := by decide
lemma pad_dot_22 : ∀ i j, i≠j → intRealDot (padContext (22 : Fin 32) i) (padContext 22 j)=0 ∧ intImagDot (padContext 22 i) (padContext 22 j)=0 := by decide
lemma pad_dot_23 : ∀ i j, i≠j → intRealDot (padContext (23 : Fin 32) i) (padContext 23 j)=0 ∧ intImagDot (padContext 23 i) (padContext 23 j)=0 := by decide
lemma pad_dot_24 : ∀ i j, i≠j → intRealDot (padContext (24 : Fin 32) i) (padContext 24 j)=0 ∧ intImagDot (padContext 24 i) (padContext 24 j)=0 := by decide
lemma pad_dot_25 : ∀ i j, i≠j → intRealDot (padContext (25 : Fin 32) i) (padContext 25 j)=0 ∧ intImagDot (padContext 25 i) (padContext 25 j)=0 := by decide
lemma pad_dot_26 : ∀ i j, i≠j → intRealDot (padContext (26 : Fin 32) i) (padContext 26 j)=0 ∧ intImagDot (padContext 26 i) (padContext 26 j)=0 := by decide
lemma pad_dot_27 : ∀ i j, i≠j → intRealDot (padContext (27 : Fin 32) i) (padContext 27 j)=0 ∧ intImagDot (padContext 27 i) (padContext 27 j)=0 := by decide
lemma pad_dot_28 : ∀ i j, i≠j → intRealDot (padContext (28 : Fin 32) i) (padContext 28 j)=0 ∧ intImagDot (padContext 28 i) (padContext 28 j)=0 := by decide
lemma pad_dot_29 : ∀ i j, i≠j → intRealDot (padContext (29 : Fin 32) i) (padContext 29 j)=0 ∧ intImagDot (padContext 29 i) (padContext 29 j)=0 := by decide
lemma pad_dot_30 : ∀ i j, i≠j → intRealDot (padContext (30 : Fin 32) i) (padContext 30 j)=0 ∧ intImagDot (padContext 30 i) (padContext 30 j)=0 := by decide
lemma pad_dot_31 : ∀ i j, i≠j → intRealDot (padContext (31 : Fin 32) i) (padContext 31 j)=0 ∧ intImagDot (padContext 31 i) (padContext 31 j)=0 := by decide
lemma pad_dot : ∀ c i j, i≠j → intRealDot (padContext c i) (padContext c j)=0 ∧ intImagDot (padContext c i) (padContext c j)=0 := by
  intro c
  fin_cases c
  · exact pad_dot_0
  · exact pad_dot_1
  · exact pad_dot_2
  · exact pad_dot_3
  · exact pad_dot_4
  · exact pad_dot_5
  · exact pad_dot_6
  · exact pad_dot_7
  · exact pad_dot_8
  · exact pad_dot_9
  · exact pad_dot_10
  · exact pad_dot_11
  · exact pad_dot_12
  · exact pad_dot_13
  · exact pad_dot_14
  · exact pad_dot_15
  · exact pad_dot_16
  · exact pad_dot_17
  · exact pad_dot_18
  · exact pad_dot_19
  · exact pad_dot_20
  · exact pad_dot_21
  · exact pad_dot_22
  · exact pad_dot_23
  · exact pad_dot_24
  · exact pad_dot_25
  · exact pad_dot_26
  · exact pad_dot_27
  · exact pad_dot_28
  · exact pad_dot_29
  · exact pad_dot_30
  · exact pad_dot_31

lemma pad_no_parallel_0 : ∀ b : Fin 48, 0≠b → intRealDot (0 : Fin 48) b^2+intImagDot 0 b^2 < intNorm 0*intNorm b := by decide
lemma pad_no_parallel_1 : ∀ b : Fin 48, 1≠b → intRealDot (1 : Fin 48) b^2+intImagDot 1 b^2 < intNorm 1*intNorm b := by decide
lemma pad_no_parallel_2 : ∀ b : Fin 48, 2≠b → intRealDot (2 : Fin 48) b^2+intImagDot 2 b^2 < intNorm 2*intNorm b := by decide
lemma pad_no_parallel_3 : ∀ b : Fin 48, 3≠b → intRealDot (3 : Fin 48) b^2+intImagDot 3 b^2 < intNorm 3*intNorm b := by decide
lemma pad_no_parallel_4 : ∀ b : Fin 48, 4≠b → intRealDot (4 : Fin 48) b^2+intImagDot 4 b^2 < intNorm 4*intNorm b := by decide
lemma pad_no_parallel_5 : ∀ b : Fin 48, 5≠b → intRealDot (5 : Fin 48) b^2+intImagDot 5 b^2 < intNorm 5*intNorm b := by decide
lemma pad_no_parallel_6 : ∀ b : Fin 48, 6≠b → intRealDot (6 : Fin 48) b^2+intImagDot 6 b^2 < intNorm 6*intNorm b := by decide
lemma pad_no_parallel_7 : ∀ b : Fin 48, 7≠b → intRealDot (7 : Fin 48) b^2+intImagDot 7 b^2 < intNorm 7*intNorm b := by decide
lemma pad_no_parallel_8 : ∀ b : Fin 48, 8≠b → intRealDot (8 : Fin 48) b^2+intImagDot 8 b^2 < intNorm 8*intNorm b := by decide
lemma pad_no_parallel_9 : ∀ b : Fin 48, 9≠b → intRealDot (9 : Fin 48) b^2+intImagDot 9 b^2 < intNorm 9*intNorm b := by decide
lemma pad_no_parallel_10 : ∀ b : Fin 48, 10≠b → intRealDot (10 : Fin 48) b^2+intImagDot 10 b^2 < intNorm 10*intNorm b := by decide
lemma pad_no_parallel_11 : ∀ b : Fin 48, 11≠b → intRealDot (11 : Fin 48) b^2+intImagDot 11 b^2 < intNorm 11*intNorm b := by decide
lemma pad_no_parallel_12 : ∀ b : Fin 48, 12≠b → intRealDot (12 : Fin 48) b^2+intImagDot 12 b^2 < intNorm 12*intNorm b := by decide
lemma pad_no_parallel_13 : ∀ b : Fin 48, 13≠b → intRealDot (13 : Fin 48) b^2+intImagDot 13 b^2 < intNorm 13*intNorm b := by decide
lemma pad_no_parallel_14 : ∀ b : Fin 48, 14≠b → intRealDot (14 : Fin 48) b^2+intImagDot 14 b^2 < intNorm 14*intNorm b := by decide
lemma pad_no_parallel_15 : ∀ b : Fin 48, 15≠b → intRealDot (15 : Fin 48) b^2+intImagDot 15 b^2 < intNorm 15*intNorm b := by decide
lemma pad_no_parallel_16 : ∀ b : Fin 48, 16≠b → intRealDot (16 : Fin 48) b^2+intImagDot 16 b^2 < intNorm 16*intNorm b := by decide
lemma pad_no_parallel_17 : ∀ b : Fin 48, 17≠b → intRealDot (17 : Fin 48) b^2+intImagDot 17 b^2 < intNorm 17*intNorm b := by decide
lemma pad_no_parallel_18 : ∀ b : Fin 48, 18≠b → intRealDot (18 : Fin 48) b^2+intImagDot 18 b^2 < intNorm 18*intNorm b := by decide
lemma pad_no_parallel_19 : ∀ b : Fin 48, 19≠b → intRealDot (19 : Fin 48) b^2+intImagDot 19 b^2 < intNorm 19*intNorm b := by decide
lemma pad_no_parallel_20 : ∀ b : Fin 48, 20≠b → intRealDot (20 : Fin 48) b^2+intImagDot 20 b^2 < intNorm 20*intNorm b := by decide
lemma pad_no_parallel_21 : ∀ b : Fin 48, 21≠b → intRealDot (21 : Fin 48) b^2+intImagDot 21 b^2 < intNorm 21*intNorm b := by decide
lemma pad_no_parallel_22 : ∀ b : Fin 48, 22≠b → intRealDot (22 : Fin 48) b^2+intImagDot 22 b^2 < intNorm 22*intNorm b := by decide
lemma pad_no_parallel_23 : ∀ b : Fin 48, 23≠b → intRealDot (23 : Fin 48) b^2+intImagDot 23 b^2 < intNorm 23*intNorm b := by decide
lemma pad_no_parallel_24 : ∀ b : Fin 48, 24≠b → intRealDot (24 : Fin 48) b^2+intImagDot 24 b^2 < intNorm 24*intNorm b := by decide
lemma pad_no_parallel_25 : ∀ b : Fin 48, 25≠b → intRealDot (25 : Fin 48) b^2+intImagDot 25 b^2 < intNorm 25*intNorm b := by decide
lemma pad_no_parallel_26 : ∀ b : Fin 48, 26≠b → intRealDot (26 : Fin 48) b^2+intImagDot 26 b^2 < intNorm 26*intNorm b := by decide
lemma pad_no_parallel_27 : ∀ b : Fin 48, 27≠b → intRealDot (27 : Fin 48) b^2+intImagDot 27 b^2 < intNorm 27*intNorm b := by decide
lemma pad_no_parallel_28 : ∀ b : Fin 48, 28≠b → intRealDot (28 : Fin 48) b^2+intImagDot 28 b^2 < intNorm 28*intNorm b := by decide
lemma pad_no_parallel_29 : ∀ b : Fin 48, 29≠b → intRealDot (29 : Fin 48) b^2+intImagDot 29 b^2 < intNorm 29*intNorm b := by decide
lemma pad_no_parallel_30 : ∀ b : Fin 48, 30≠b → intRealDot (30 : Fin 48) b^2+intImagDot 30 b^2 < intNorm 30*intNorm b := by decide
lemma pad_no_parallel_31 : ∀ b : Fin 48, 31≠b → intRealDot (31 : Fin 48) b^2+intImagDot 31 b^2 < intNorm 31*intNorm b := by decide
lemma pad_no_parallel_32 : ∀ b : Fin 48, 32≠b → intRealDot (32 : Fin 48) b^2+intImagDot 32 b^2 < intNorm 32*intNorm b := by decide
lemma pad_no_parallel_33 : ∀ b : Fin 48, 33≠b → intRealDot (33 : Fin 48) b^2+intImagDot 33 b^2 < intNorm 33*intNorm b := by decide
lemma pad_no_parallel_34 : ∀ b : Fin 48, 34≠b → intRealDot (34 : Fin 48) b^2+intImagDot 34 b^2 < intNorm 34*intNorm b := by decide
lemma pad_no_parallel_35 : ∀ b : Fin 48, 35≠b → intRealDot (35 : Fin 48) b^2+intImagDot 35 b^2 < intNorm 35*intNorm b := by decide
lemma pad_no_parallel_36 : ∀ b : Fin 48, 36≠b → intRealDot (36 : Fin 48) b^2+intImagDot 36 b^2 < intNorm 36*intNorm b := by decide
lemma pad_no_parallel_37 : ∀ b : Fin 48, 37≠b → intRealDot (37 : Fin 48) b^2+intImagDot 37 b^2 < intNorm 37*intNorm b := by decide
lemma pad_no_parallel_38 : ∀ b : Fin 48, 38≠b → intRealDot (38 : Fin 48) b^2+intImagDot 38 b^2 < intNorm 38*intNorm b := by decide
lemma pad_no_parallel_39 : ∀ b : Fin 48, 39≠b → intRealDot (39 : Fin 48) b^2+intImagDot 39 b^2 < intNorm 39*intNorm b := by decide
lemma pad_no_parallel_40 : ∀ b : Fin 48, 40≠b → intRealDot (40 : Fin 48) b^2+intImagDot 40 b^2 < intNorm 40*intNorm b := by decide
lemma pad_no_parallel_41 : ∀ b : Fin 48, 41≠b → intRealDot (41 : Fin 48) b^2+intImagDot 41 b^2 < intNorm 41*intNorm b := by decide
lemma pad_no_parallel_42 : ∀ b : Fin 48, 42≠b → intRealDot (42 : Fin 48) b^2+intImagDot 42 b^2 < intNorm 42*intNorm b := by decide
lemma pad_no_parallel_43 : ∀ b : Fin 48, 43≠b → intRealDot (43 : Fin 48) b^2+intImagDot 43 b^2 < intNorm 43*intNorm b := by decide
lemma pad_no_parallel_44 : ∀ b : Fin 48, 44≠b → intRealDot (44 : Fin 48) b^2+intImagDot 44 b^2 < intNorm 44*intNorm b := by decide
lemma pad_no_parallel_45 : ∀ b : Fin 48, 45≠b → intRealDot (45 : Fin 48) b^2+intImagDot 45 b^2 < intNorm 45*intNorm b := by decide
lemma pad_no_parallel_46 : ∀ b : Fin 48, 46≠b → intRealDot (46 : Fin 48) b^2+intImagDot 46 b^2 < intNorm 46*intNorm b := by decide
lemma pad_no_parallel_47 : ∀ b : Fin 48, 47≠b → intRealDot (47 : Fin 48) b^2+intImagDot 47 b^2 < intNorm 47*intNorm b := by decide
lemma pad_no_parallel : ∀ a b : Fin 48, a≠b → intRealDot a b^2+intImagDot a b^2 < intNorm a*intNorm b := by
  intro a
  fin_cases a
  · exact pad_no_parallel_0
  · exact pad_no_parallel_1
  · exact pad_no_parallel_2
  · exact pad_no_parallel_3
  · exact pad_no_parallel_4
  · exact pad_no_parallel_5
  · exact pad_no_parallel_6
  · exact pad_no_parallel_7
  · exact pad_no_parallel_8
  · exact pad_no_parallel_9
  · exact pad_no_parallel_10
  · exact pad_no_parallel_11
  · exact pad_no_parallel_12
  · exact pad_no_parallel_13
  · exact pad_no_parallel_14
  · exact pad_no_parallel_15
  · exact pad_no_parallel_16
  · exact pad_no_parallel_17
  · exact pad_no_parallel_18
  · exact pad_no_parallel_19
  · exact pad_no_parallel_20
  · exact pad_no_parallel_21
  · exact pad_no_parallel_22
  · exact pad_no_parallel_23
  · exact pad_no_parallel_24
  · exact pad_no_parallel_25
  · exact pad_no_parallel_26
  · exact pad_no_parallel_27
  · exact pad_no_parallel_28
  · exact pad_no_parallel_29
  · exact pad_no_parallel_30
  · exact pad_no_parallel_31
  · exact pad_no_parallel_32
  · exact pad_no_parallel_33
  · exact pad_no_parallel_34
  · exact pad_no_parallel_35
  · exact pad_no_parallel_36
  · exact pad_no_parallel_37
  · exact pad_no_parallel_38
  · exact pad_no_parallel_39
  · exact pad_no_parallel_40
  · exact pad_no_parallel_41
  · exact pad_no_parallel_42
  · exact pad_no_parallel_43
  · exact pad_no_parallel_44
  · exact pad_no_parallel_45
  · exact pad_no_parallel_46
  · exact pad_no_parallel_47

lemma pad_context_distinct_0 : ∀ c' : Fin 32, 0≠c' → Finset.univ.image (padContext (0 : Fin 32)) ≠ Finset.univ.image (padContext c') := by decide
lemma pad_context_distinct_1 : ∀ c' : Fin 32, 1≠c' → Finset.univ.image (padContext (1 : Fin 32)) ≠ Finset.univ.image (padContext c') := by decide
lemma pad_context_distinct_2 : ∀ c' : Fin 32, 2≠c' → Finset.univ.image (padContext (2 : Fin 32)) ≠ Finset.univ.image (padContext c') := by decide
lemma pad_context_distinct_3 : ∀ c' : Fin 32, 3≠c' → Finset.univ.image (padContext (3 : Fin 32)) ≠ Finset.univ.image (padContext c') := by decide
lemma pad_context_distinct_4 : ∀ c' : Fin 32, 4≠c' → Finset.univ.image (padContext (4 : Fin 32)) ≠ Finset.univ.image (padContext c') := by decide
lemma pad_context_distinct_5 : ∀ c' : Fin 32, 5≠c' → Finset.univ.image (padContext (5 : Fin 32)) ≠ Finset.univ.image (padContext c') := by decide
lemma pad_context_distinct_6 : ∀ c' : Fin 32, 6≠c' → Finset.univ.image (padContext (6 : Fin 32)) ≠ Finset.univ.image (padContext c') := by decide
lemma pad_context_distinct_7 : ∀ c' : Fin 32, 7≠c' → Finset.univ.image (padContext (7 : Fin 32)) ≠ Finset.univ.image (padContext c') := by decide
lemma pad_context_distinct_8 : ∀ c' : Fin 32, 8≠c' → Finset.univ.image (padContext (8 : Fin 32)) ≠ Finset.univ.image (padContext c') := by decide
lemma pad_context_distinct_9 : ∀ c' : Fin 32, 9≠c' → Finset.univ.image (padContext (9 : Fin 32)) ≠ Finset.univ.image (padContext c') := by decide
lemma pad_context_distinct_10 : ∀ c' : Fin 32, 10≠c' → Finset.univ.image (padContext (10 : Fin 32)) ≠ Finset.univ.image (padContext c') := by decide
lemma pad_context_distinct_11 : ∀ c' : Fin 32, 11≠c' → Finset.univ.image (padContext (11 : Fin 32)) ≠ Finset.univ.image (padContext c') := by decide
lemma pad_context_distinct_12 : ∀ c' : Fin 32, 12≠c' → Finset.univ.image (padContext (12 : Fin 32)) ≠ Finset.univ.image (padContext c') := by decide
lemma pad_context_distinct_13 : ∀ c' : Fin 32, 13≠c' → Finset.univ.image (padContext (13 : Fin 32)) ≠ Finset.univ.image (padContext c') := by decide
lemma pad_context_distinct_14 : ∀ c' : Fin 32, 14≠c' → Finset.univ.image (padContext (14 : Fin 32)) ≠ Finset.univ.image (padContext c') := by decide
lemma pad_context_distinct_15 : ∀ c' : Fin 32, 15≠c' → Finset.univ.image (padContext (15 : Fin 32)) ≠ Finset.univ.image (padContext c') := by decide
lemma pad_context_distinct_16 : ∀ c' : Fin 32, 16≠c' → Finset.univ.image (padContext (16 : Fin 32)) ≠ Finset.univ.image (padContext c') := by decide
lemma pad_context_distinct_17 : ∀ c' : Fin 32, 17≠c' → Finset.univ.image (padContext (17 : Fin 32)) ≠ Finset.univ.image (padContext c') := by decide
lemma pad_context_distinct_18 : ∀ c' : Fin 32, 18≠c' → Finset.univ.image (padContext (18 : Fin 32)) ≠ Finset.univ.image (padContext c') := by decide
lemma pad_context_distinct_19 : ∀ c' : Fin 32, 19≠c' → Finset.univ.image (padContext (19 : Fin 32)) ≠ Finset.univ.image (padContext c') := by decide
lemma pad_context_distinct_20 : ∀ c' : Fin 32, 20≠c' → Finset.univ.image (padContext (20 : Fin 32)) ≠ Finset.univ.image (padContext c') := by decide
lemma pad_context_distinct_21 : ∀ c' : Fin 32, 21≠c' → Finset.univ.image (padContext (21 : Fin 32)) ≠ Finset.univ.image (padContext c') := by decide
lemma pad_context_distinct_22 : ∀ c' : Fin 32, 22≠c' → Finset.univ.image (padContext (22 : Fin 32)) ≠ Finset.univ.image (padContext c') := by decide
lemma pad_context_distinct_23 : ∀ c' : Fin 32, 23≠c' → Finset.univ.image (padContext (23 : Fin 32)) ≠ Finset.univ.image (padContext c') := by decide
lemma pad_context_distinct_24 : ∀ c' : Fin 32, 24≠c' → Finset.univ.image (padContext (24 : Fin 32)) ≠ Finset.univ.image (padContext c') := by decide
lemma pad_context_distinct_25 : ∀ c' : Fin 32, 25≠c' → Finset.univ.image (padContext (25 : Fin 32)) ≠ Finset.univ.image (padContext c') := by decide
lemma pad_context_distinct_26 : ∀ c' : Fin 32, 26≠c' → Finset.univ.image (padContext (26 : Fin 32)) ≠ Finset.univ.image (padContext c') := by decide
lemma pad_context_distinct_27 : ∀ c' : Fin 32, 27≠c' → Finset.univ.image (padContext (27 : Fin 32)) ≠ Finset.univ.image (padContext c') := by decide
lemma pad_context_distinct_28 : ∀ c' : Fin 32, 28≠c' → Finset.univ.image (padContext (28 : Fin 32)) ≠ Finset.univ.image (padContext c') := by decide
lemma pad_context_distinct_29 : ∀ c' : Fin 32, 29≠c' → Finset.univ.image (padContext (29 : Fin 32)) ≠ Finset.univ.image (padContext c') := by decide
lemma pad_context_distinct_30 : ∀ c' : Fin 32, 30≠c' → Finset.univ.image (padContext (30 : Fin 32)) ≠ Finset.univ.image (padContext c') := by decide
lemma pad_context_distinct_31 : ∀ c' : Fin 32, 31≠c' → Finset.univ.image (padContext (31 : Fin 32)) ≠ Finset.univ.image (padContext c') := by decide
lemma pad_context_distinct : ∀ c c' : Fin 32, c≠c' → Finset.univ.image (padContext c) ≠ Finset.univ.image (padContext c') := by
  intro c
  fin_cases c
  · exact pad_context_distinct_0
  · exact pad_context_distinct_1
  · exact pad_context_distinct_2
  · exact pad_context_distinct_3
  · exact pad_context_distinct_4
  · exact pad_context_distinct_5
  · exact pad_context_distinct_6
  · exact pad_context_distinct_7
  · exact pad_context_distinct_8
  · exact pad_context_distinct_9
  · exact pad_context_distinct_10
  · exact pad_context_distinct_11
  · exact pad_context_distinct_12
  · exact pad_context_distinct_13
  · exact pad_context_distinct_14
  · exact pad_context_distinct_15
  · exact pad_context_distinct_16
  · exact pad_context_distinct_17
  · exact pad_context_distinct_18
  · exact pad_context_distinct_19
  · exact pad_context_distinct_20
  · exact pad_context_distinct_21
  · exact pad_context_distinct_22
  · exact pad_context_distinct_23
  · exact pad_context_distinct_24
  · exact pad_context_distinct_25
  · exact pad_context_distinct_26
  · exact pad_context_distinct_27
  · exact pad_context_distinct_28
  · exact pad_context_distinct_29
  · exact pad_context_distinct_30
  · exact pad_context_distinct_31

lemma pad_occurs_twice_0 : ∃ c c' : Fin 32, c≠c' ∧ (0:Fin 48) ∈ Finset.univ.image (padContext c) ∧ (0:Fin 48) ∈ Finset.univ.image (padContext c') := by
  exact ⟨0,1,by decide,by decide,by decide⟩
lemma pad_occurs_twice_1 : ∃ c c' : Fin 32, c≠c' ∧ (1:Fin 48) ∈ Finset.univ.image (padContext c) ∧ (1:Fin 48) ∈ Finset.univ.image (padContext c') := by
  exact ⟨2,3,by decide,by decide,by decide⟩
lemma pad_occurs_twice_2 : ∃ c c' : Fin 32, c≠c' ∧ (2:Fin 48) ∈ Finset.univ.image (padContext c) ∧ (2:Fin 48) ∈ Finset.univ.image (padContext c') := by
  exact ⟨4,5,by decide,by decide,by decide⟩
lemma pad_occurs_twice_3 : ∃ c c' : Fin 32, c≠c' ∧ (3:Fin 48) ∈ Finset.univ.image (padContext c) ∧ (3:Fin 48) ∈ Finset.univ.image (padContext c') := by
  exact ⟨6,7,by decide,by decide,by decide⟩
lemma pad_occurs_twice_4 : ∃ c c' : Fin 32, c≠c' ∧ (4:Fin 48) ∈ Finset.univ.image (padContext c) ∧ (4:Fin 48) ∈ Finset.univ.image (padContext c') := by
  exact ⟨8,9,by decide,by decide,by decide⟩
lemma pad_occurs_twice_5 : ∃ c c' : Fin 32, c≠c' ∧ (5:Fin 48) ∈ Finset.univ.image (padContext c) ∧ (5:Fin 48) ∈ Finset.univ.image (padContext c') := by
  exact ⟨10,11,by decide,by decide,by decide⟩
lemma pad_occurs_twice_6 : ∃ c c' : Fin 32, c≠c' ∧ (6:Fin 48) ∈ Finset.univ.image (padContext c) ∧ (6:Fin 48) ∈ Finset.univ.image (padContext c') := by
  exact ⟨12,13,by decide,by decide,by decide⟩
lemma pad_occurs_twice_7 : ∃ c c' : Fin 32, c≠c' ∧ (7:Fin 48) ∈ Finset.univ.image (padContext c) ∧ (7:Fin 48) ∈ Finset.univ.image (padContext c') := by
  exact ⟨14,15,by decide,by decide,by decide⟩
lemma pad_occurs_twice_8 : ∃ c c' : Fin 32, c≠c' ∧ (8:Fin 48) ∈ Finset.univ.image (padContext c) ∧ (8:Fin 48) ∈ Finset.univ.image (padContext c') := by
  exact ⟨16,17,by decide,by decide,by decide⟩
lemma pad_occurs_twice_9 : ∃ c c' : Fin 32, c≠c' ∧ (9:Fin 48) ∈ Finset.univ.image (padContext c) ∧ (9:Fin 48) ∈ Finset.univ.image (padContext c') := by
  exact ⟨18,19,by decide,by decide,by decide⟩
lemma pad_occurs_twice_10 : ∃ c c' : Fin 32, c≠c' ∧ (10:Fin 48) ∈ Finset.univ.image (padContext c) ∧ (10:Fin 48) ∈ Finset.univ.image (padContext c') := by
  exact ⟨20,21,by decide,by decide,by decide⟩
lemma pad_occurs_twice_11 : ∃ c c' : Fin 32, c≠c' ∧ (11:Fin 48) ∈ Finset.univ.image (padContext c) ∧ (11:Fin 48) ∈ Finset.univ.image (padContext c') := by
  exact ⟨22,23,by decide,by decide,by decide⟩
lemma pad_occurs_twice_12 : ∃ c c' : Fin 32, c≠c' ∧ (12:Fin 48) ∈ Finset.univ.image (padContext c) ∧ (12:Fin 48) ∈ Finset.univ.image (padContext c') := by
  exact ⟨22,24,by decide,by decide,by decide⟩
lemma pad_occurs_twice_13 : ∃ c c' : Fin 32, c≠c' ∧ (13:Fin 48) ∈ Finset.univ.image (padContext c) ∧ (13:Fin 48) ∈ Finset.univ.image (padContext c') := by
  exact ⟨18,25,by decide,by decide,by decide⟩
lemma pad_occurs_twice_14 : ∃ c c' : Fin 32, c≠c' ∧ (14:Fin 48) ∈ Finset.univ.image (padContext c) ∧ (14:Fin 48) ∈ Finset.univ.image (padContext c') := by
  exact ⟨20,26,by decide,by decide,by decide⟩
lemma pad_occurs_twice_15 : ∃ c c' : Fin 32, c≠c' ∧ (15:Fin 48) ∈ Finset.univ.image (padContext c) ∧ (15:Fin 48) ∈ Finset.univ.image (padContext c') := by
  exact ⟨16,27,by decide,by decide,by decide⟩
lemma pad_occurs_twice_16 : ∃ c c' : Fin 32, c≠c' ∧ (16:Fin 48) ∈ Finset.univ.image (padContext c) ∧ (16:Fin 48) ∈ Finset.univ.image (padContext c') := by
  exact ⟨4,28,by decide,by decide,by decide⟩
lemma pad_occurs_twice_17 : ∃ c c' : Fin 32, c≠c' ∧ (17:Fin 48) ∈ Finset.univ.image (padContext c) ∧ (17:Fin 48) ∈ Finset.univ.image (padContext c') := by
  exact ⟨6,29,by decide,by decide,by decide⟩
lemma pad_occurs_twice_18 : ∃ c c' : Fin 32, c≠c' ∧ (18:Fin 48) ∈ Finset.univ.image (padContext c) ∧ (18:Fin 48) ∈ Finset.univ.image (padContext c') := by
  exact ⟨0,30,by decide,by decide,by decide⟩
lemma pad_occurs_twice_19 : ∃ c c' : Fin 32, c≠c' ∧ (19:Fin 48) ∈ Finset.univ.image (padContext c) ∧ (19:Fin 48) ∈ Finset.univ.image (padContext c') := by
  exact ⟨2,31,by decide,by decide,by decide⟩
lemma pad_occurs_twice_20 : ∃ c c' : Fin 32, c≠c' ∧ (20:Fin 48) ∈ Finset.univ.image (padContext c) ∧ (20:Fin 48) ∈ Finset.univ.image (padContext c') := by
  exact ⟨12,31,by decide,by decide,by decide⟩
lemma pad_occurs_twice_21 : ∃ c c' : Fin 32, c≠c' ∧ (21:Fin 48) ∈ Finset.univ.image (padContext c) ∧ (21:Fin 48) ∈ Finset.univ.image (padContext c') := by
  exact ⟨14,29,by decide,by decide,by decide⟩
lemma pad_occurs_twice_22 : ∃ c c' : Fin 32, c≠c' ∧ (22:Fin 48) ∈ Finset.univ.image (padContext c) ∧ (22:Fin 48) ∈ Finset.univ.image (padContext c') := by
  exact ⟨8,30,by decide,by decide,by decide⟩
lemma pad_occurs_twice_23 : ∃ c c' : Fin 32, c≠c' ∧ (23:Fin 48) ∈ Finset.univ.image (padContext c) ∧ (23:Fin 48) ∈ Finset.univ.image (padContext c') := by
  exact ⟨10,28,by decide,by decide,by decide⟩
lemma pad_occurs_twice_24 : ∃ c c' : Fin 32, c≠c' ∧ (24:Fin 48) ∈ Finset.univ.image (padContext c) ∧ (24:Fin 48) ∈ Finset.univ.image (padContext c') := by
  exact ⟨7,21,by decide,by decide,by decide⟩
lemma pad_occurs_twice_25 : ∃ c c' : Fin 32, c≠c' ∧ (25:Fin 48) ∈ Finset.univ.image (padContext c) ∧ (25:Fin 48) ∈ Finset.univ.image (padContext c') := by
  exact ⟨3,23,by decide,by decide,by decide⟩
lemma pad_occurs_twice_26 : ∃ c c' : Fin 32, c≠c' ∧ (26:Fin 48) ∈ Finset.univ.image (padContext c) ∧ (26:Fin 48) ∈ Finset.univ.image (padContext c') := by
  exact ⟨5,17,by decide,by decide,by decide⟩
lemma pad_occurs_twice_27 : ∃ c c' : Fin 32, c≠c' ∧ (27:Fin 48) ∈ Finset.univ.image (padContext c) ∧ (27:Fin 48) ∈ Finset.univ.image (padContext c') := by
  exact ⟨1,19,by decide,by decide,by decide⟩
lemma pad_occurs_twice_28 : ∃ c c' : Fin 32, c≠c' ∧ (28:Fin 48) ∈ Finset.univ.image (padContext c) ∧ (28:Fin 48) ∈ Finset.univ.image (padContext c') := by
  exact ⟨15,26,by decide,by decide,by decide⟩
lemma pad_occurs_twice_29 : ∃ c c' : Fin 32, c≠c' ∧ (29:Fin 48) ∈ Finset.univ.image (padContext c) ∧ (29:Fin 48) ∈ Finset.univ.image (padContext c') := by
  exact ⟨11,27,by decide,by decide,by decide⟩
lemma pad_occurs_twice_30 : ∃ c c' : Fin 32, c≠c' ∧ (30:Fin 48) ∈ Finset.univ.image (padContext c) ∧ (30:Fin 48) ∈ Finset.univ.image (padContext c') := by
  exact ⟨13,24,by decide,by decide,by decide⟩
lemma pad_occurs_twice_31 : ∃ c c' : Fin 32, c≠c' ∧ (31:Fin 48) ∈ Finset.univ.image (padContext c) ∧ (31:Fin 48) ∈ Finset.univ.image (padContext c') := by
  exact ⟨9,25,by decide,by decide,by decide⟩
lemma pad_occurs_twice_32 : ∃ c c' : Fin 32, c≠c' ∧ (32:Fin 48) ∈ Finset.univ.image (padContext c) ∧ (32:Fin 48) ∈ Finset.univ.image (padContext c') := by
  exact ⟨15,23,by decide,by decide,by decide⟩
lemma pad_occurs_twice_33 : ∃ c c' : Fin 32, c≠c' ∧ (33:Fin 48) ∈ Finset.univ.image (padContext c) ∧ (33:Fin 48) ∈ Finset.univ.image (padContext c') := by
  exact ⟨13,19,by decide,by decide,by decide⟩
lemma pad_occurs_twice_34 : ∃ c c' : Fin 32, c≠c' ∧ (34:Fin 48) ∈ Finset.univ.image (padContext c) ∧ (34:Fin 48) ∈ Finset.univ.image (padContext c') := by
  exact ⟨11,21,by decide,by decide,by decide⟩
lemma pad_occurs_twice_35 : ∃ c c' : Fin 32, c≠c' ∧ (35:Fin 48) ∈ Finset.univ.image (padContext c) ∧ (35:Fin 48) ∈ Finset.univ.image (padContext c') := by
  exact ⟨9,17,by decide,by decide,by decide⟩
lemma pad_occurs_twice_36 : ∃ c c' : Fin 32, c≠c' ∧ (36:Fin 48) ∈ Finset.univ.image (padContext c) ∧ (36:Fin 48) ∈ Finset.univ.image (padContext c') := by
  exact ⟨25,31,by decide,by decide,by decide⟩
lemma pad_occurs_twice_37 : ∃ c c' : Fin 32, c≠c' ∧ (37:Fin 48) ∈ Finset.univ.image (padContext c) ∧ (37:Fin 48) ∈ Finset.univ.image (padContext c') := by
  exact ⟨27,30,by decide,by decide,by decide⟩
lemma pad_occurs_twice_38 : ∃ c c' : Fin 32, c≠c' ∧ (38:Fin 48) ∈ Finset.univ.image (padContext c) ∧ (38:Fin 48) ∈ Finset.univ.image (padContext c') := by
  exact ⟨24,29,by decide,by decide,by decide⟩
lemma pad_occurs_twice_39 : ∃ c c' : Fin 32, c≠c' ∧ (39:Fin 48) ∈ Finset.univ.image (padContext c) ∧ (39:Fin 48) ∈ Finset.univ.image (padContext c') := by
  exact ⟨26,28,by decide,by decide,by decide⟩
lemma pad_occurs_twice_40 : ∃ c c' : Fin 32, c≠c' ∧ (40:Fin 48) ∈ Finset.univ.image (padContext c) ∧ (40:Fin 48) ∈ Finset.univ.image (padContext c') := by
  exact ⟨6,16,by decide,by decide,by decide⟩
lemma pad_occurs_twice_41 : ∃ c c' : Fin 32, c≠c' ∧ (41:Fin 48) ∈ Finset.univ.image (padContext c) ∧ (41:Fin 48) ∈ Finset.univ.image (padContext c') := by
  exact ⟨2,20,by decide,by decide,by decide⟩
lemma pad_occurs_twice_42 : ∃ c c' : Fin 32, c≠c' ∧ (42:Fin 48) ∈ Finset.univ.image (padContext c) ∧ (42:Fin 48) ∈ Finset.univ.image (padContext c') := by
  exact ⟨4,18,by decide,by decide,by decide⟩
lemma pad_occurs_twice_43 : ∃ c c' : Fin 32, c≠c' ∧ (43:Fin 48) ∈ Finset.univ.image (padContext c) ∧ (43:Fin 48) ∈ Finset.univ.image (padContext c') := by
  exact ⟨0,22,by decide,by decide,by decide⟩
lemma pad_occurs_twice_44 : ∃ c c' : Fin 32, c≠c' ∧ (44:Fin 48) ∈ Finset.univ.image (padContext c) ∧ (44:Fin 48) ∈ Finset.univ.image (padContext c') := by
  exact ⟨1,10,by decide,by decide,by decide⟩
lemma pad_occurs_twice_45 : ∃ c c' : Fin 32, c≠c' ∧ (45:Fin 48) ∈ Finset.univ.image (padContext c) ∧ (45:Fin 48) ∈ Finset.univ.image (padContext c') := by
  exact ⟨5,14,by decide,by decide,by decide⟩
lemma pad_occurs_twice_46 : ∃ c c' : Fin 32, c≠c' ∧ (46:Fin 48) ∈ Finset.univ.image (padContext c) ∧ (46:Fin 48) ∈ Finset.univ.image (padContext c') := by
  exact ⟨3,8,by decide,by decide,by decide⟩
lemma pad_occurs_twice_47 : ∃ c c' : Fin 32, c≠c' ∧ (47:Fin 48) ∈ Finset.univ.image (padContext c) ∧ (47:Fin 48) ∈ Finset.univ.image (padContext c') := by
  exact ⟨7,12,by decide,by decide,by decide⟩
lemma pad_occurs_twice : ∀ a : Fin 48, ∃ c c' : Fin 32, c≠c' ∧ a ∈ Finset.univ.image (padContext c) ∧ a ∈ Finset.univ.image (padContext c') := by
  intro a
  fin_cases a
  · exact pad_occurs_twice_0
  · exact pad_occurs_twice_1
  · exact pad_occurs_twice_2
  · exact pad_occurs_twice_3
  · exact pad_occurs_twice_4
  · exact pad_occurs_twice_5
  · exact pad_occurs_twice_6
  · exact pad_occurs_twice_7
  · exact pad_occurs_twice_8
  · exact pad_occurs_twice_9
  · exact pad_occurs_twice_10
  · exact pad_occurs_twice_11
  · exact pad_occurs_twice_12
  · exact pad_occurs_twice_13
  · exact pad_occurs_twice_14
  · exact pad_occurs_twice_15
  · exact pad_occurs_twice_16
  · exact pad_occurs_twice_17
  · exact pad_occurs_twice_18
  · exact pad_occurs_twice_19
  · exact pad_occurs_twice_20
  · exact pad_occurs_twice_21
  · exact pad_occurs_twice_22
  · exact pad_occurs_twice_23
  · exact pad_occurs_twice_24
  · exact pad_occurs_twice_25
  · exact pad_occurs_twice_26
  · exact pad_occurs_twice_27
  · exact pad_occurs_twice_28
  · exact pad_occurs_twice_29
  · exact pad_occurs_twice_30
  · exact pad_occurs_twice_31
  · exact pad_occurs_twice_32
  · exact pad_occurs_twice_33
  · exact pad_occurs_twice_34
  · exact pad_occurs_twice_35
  · exact pad_occurs_twice_36
  · exact pad_occurs_twice_37
  · exact pad_occurs_twice_38
  · exact pad_occurs_twice_39
  · exact pad_occurs_twice_40
  · exact pad_occurs_twice_41
  · exact pad_occurs_twice_42
  · exact pad_occurs_twice_43
  · exact pad_occurs_twice_44
  · exact pad_occurs_twice_45
  · exact pad_occurs_twice_46
  · exact pad_occurs_twice_47

end ContextualityStudy
