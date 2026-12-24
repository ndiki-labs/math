module
import all Init.Data.List.SplitOn.Basic
import all RamseyC11.ColourStability.Part01
import all RamseyC9.BrandtNine
import all RamseyC9.DenseBlock

section
namespace RamseyC11

open RamseyC9

/-- Matched neighbours of the first and last vertices of a spanning rim.
Each entry stores the two neighbours and a cycle using only rim edges
and the two matched edges. -/
private def spokeWitnesses : Nat → List (Nat × Nat × List Nat)
  | 12 => [
    (4, 2, [0, 1, 2, 11, 10, 9, 8, 7, 6, 5, 4]),
    (5, 3, [0, 1, 2, 3, 11, 10, 9, 8, 7, 6, 5]),
    (6, 4, [0, 1, 2, 3, 4, 11, 10, 9, 8, 7, 6]),
    (7, 5, [0, 1, 2, 3, 4, 5, 11, 10, 9, 8, 7]),
    (8, 6, [0, 1, 2, 3, 4, 5, 6, 11, 10, 9, 8]),
    (9, 7, [0, 1, 2, 3, 4, 5, 6, 7, 11, 10, 9])]
  | 13 => [
    (2, 10, [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12]),
    (4, 1, [0, 1, 12, 11, 10, 9, 8, 7, 6, 5, 4]),
    (6, 3, [0, 1, 2, 3, 12, 11, 10, 9, 8, 7, 6]),
    (7, 4, [0, 1, 2, 3, 4, 12, 11, 10, 9, 8, 7]),
    (8, 5, [0, 1, 2, 3, 4, 5, 12, 11, 10, 9, 8]),
    (9, 6, [0, 1, 2, 3, 4, 5, 6, 12, 11, 10, 9]),
    (11, 8, [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 11])]
  | 14 => [
    (2, 10, [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13]),
    (3, 11, [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13]),
    (5, 1, [0, 1, 13, 12, 11, 10, 9, 8, 7, 6, 5]),
    (6, 2, [0, 1, 2, 13, 12, 11, 10, 9, 8, 7, 6]),
    (8, 4, [0, 1, 2, 3, 4, 13, 12, 11, 10, 9, 8]),
    (9, 5, [0, 1, 2, 3, 4, 5, 13, 12, 11, 10, 9]),
    (11, 7, [0, 1, 2, 3, 4, 5, 6, 7, 13, 12, 11]),
    (12, 8, [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 12])]
  | 15 => [
    (2, 10, [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14]),
    (3, 11, [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14]),
    (4, 12, [0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14]),
    (6, 1, [0, 1, 14, 13, 12, 11, 10, 9, 8, 7, 6]),
    (7, 2, [0, 1, 2, 14, 13, 12, 11, 10, 9, 8, 7]),
    (8, 3, [0, 1, 2, 3, 14, 13, 12, 11, 10, 9, 8]),
    (11, 6, [0, 1, 2, 3, 4, 5, 6, 14, 13, 12, 11]),
    (12, 7, [0, 1, 2, 3, 4, 5, 6, 7, 14, 13, 12]),
    (13, 8, [0, 1, 2, 3, 4, 5, 6, 7, 8, 14, 13])]
  | 16 => [
    (2, 10, [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15]),
    (3, 11, [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15]),
    (4, 12, [0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15]),
    (5, 13, [0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15]),
    (7, 1, [0, 1, 15, 14, 13, 12, 11, 10, 9, 8, 7]),
    (8, 2, [0, 1, 2, 15, 14, 13, 12, 11, 10, 9, 8]),
    (9, 3, [0, 1, 2, 3, 15, 14, 13, 12, 11, 10, 9]),
    (12, 4, [0, 12, 11, 10, 9, 8, 7, 6, 5, 4, 15]),
    (13, 7, [0, 1, 2, 3, 4, 5, 6, 7, 15, 14, 13]),
    (14, 8, [0, 1, 2, 3, 4, 5, 6, 7, 8, 15, 14])]
  | 17 => [
    (2, 10, [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16]),
    (3, 11, [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16]),
    (4, 12, [0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16]),
    (5, 13, [0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16]),
    (6, 14, [0, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16]),
    (8, 1, [0, 1, 16, 15, 14, 13, 12, 11, 10, 9, 8]),
    (9, 2, [0, 1, 2, 16, 15, 14, 13, 12, 11, 10, 9]),
    (11, 3, [0, 11, 10, 9, 8, 7, 6, 5, 4, 3, 16]),
    (12, 4, [0, 12, 11, 10, 9, 8, 7, 6, 5, 4, 16]),
    (13, 5, [0, 13, 12, 11, 10, 9, 8, 7, 6, 5, 16]),
    (14, 7, [0, 1, 2, 3, 4, 5, 6, 7, 16, 15, 14])]
  | 18 => [
    (2, 10, [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17]),
    (3, 11, [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17]),
    (4, 12, [0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17]),
    (5, 13, [0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17]),
    (6, 14, [0, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17]),
    (7, 15, [0, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17]),
    (9, 1, [0, 1, 17, 16, 15, 14, 13, 12, 11, 10, 9]),
    (11, 3, [0, 1, 2, 3, 17, 16, 15, 14, 13, 12, 11]),
    (12, 4, [0, 1, 2, 3, 4, 17, 16, 15, 14, 13, 12]),
    (13, 5, [0, 1, 2, 3, 4, 5, 17, 16, 15, 14, 13]),
    (14, 6, [0, 1, 2, 3, 4, 5, 6, 17, 16, 15, 14]),
    (16, 8, [0, 1, 2, 3, 4, 5, 6, 7, 8, 17, 16])]
  | 19 => [
    (2, 10, [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 18]),
    (3, 11, [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18]),
    (4, 12, [0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 18]),
    (5, 13, [0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 18]),
    (6, 14, [0, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18]),
    (7, 15, [0, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18]),
    (8, 16, [0, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18]),
    (11, 2, [0, 1, 2, 18, 17, 16, 15, 14, 13, 12, 11]),
    (12, 3, [0, 1, 2, 3, 18, 17, 16, 15, 14, 13, 12]),
    (13, 4, [0, 1, 2, 3, 4, 18, 17, 16, 15, 14, 13]),
    (14, 5, [0, 1, 2, 3, 4, 5, 18, 17, 16, 15, 14]),
    (15, 6, [0, 1, 2, 3, 4, 5, 6, 18, 17, 16, 15]),
    (16, 7, [0, 1, 2, 3, 4, 5, 6, 7, 18, 17, 16])]
  | 20 => [
    (2, 10, [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 19]),
    (3, 11, [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 19]),
    (4, 12, [0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 19]),
    (5, 13, [0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 19]),
    (6, 14, [0, 6, 7, 8, 9, 10, 11, 12, 13, 14, 19]),
    (7, 15, [0, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19]),
    (8, 16, [0, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19]),
    (9, 17, [0, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19]),
    (11, 1, [0, 1, 19, 18, 17, 16, 15, 14, 13, 12, 11]),
    (12, 2, [0, 1, 2, 19, 18, 17, 16, 15, 14, 13, 12]),
    (13, 3, [0, 1, 2, 3, 19, 18, 17, 16, 15, 14, 13]),
    (14, 4, [0, 1, 2, 3, 4, 19, 18, 17, 16, 15, 14]),
    (15, 5, [0, 1, 2, 3, 4, 5, 19, 18, 17, 16, 15]),
    (16, 6, [0, 1, 2, 3, 4, 5, 6, 19, 18, 17, 16]),
    (17, 7, [0, 1, 2, 3, 4, 5, 6, 7, 19, 18, 17]),
    (18, 8, [0, 1, 2, 3, 4, 5, 6, 7, 8, 19, 18])]
  | 21 => [
    (3, 11, [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 20]),
    (4, 12, [0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 20]),
    (5, 13, [0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 20]),
    (6, 14, [0, 6, 7, 8, 9, 10, 11, 12, 13, 14, 20]),
    (7, 15, [0, 7, 8, 9, 10, 11, 12, 13, 14, 15, 20]),
    (8, 16, [0, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20]),
    (9, 17, [0, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20]),
    (12, 1, [0, 1, 20, 19, 18, 17, 16, 15, 14, 13, 12]),
    (13, 2, [0, 1, 2, 20, 19, 18, 17, 16, 15, 14, 13]),
    (14, 3, [0, 1, 2, 3, 20, 19, 18, 17, 16, 15, 14]),
    (15, 4, [0, 1, 2, 3, 4, 20, 19, 18, 17, 16, 15]),
    (16, 5, [0, 1, 2, 3, 4, 5, 20, 19, 18, 17, 16]),
    (17, 6, [0, 1, 2, 3, 4, 5, 6, 20, 19, 18, 17]),
    (18, 7, [0, 1, 2, 3, 4, 5, 6, 7, 20, 19, 18]),
    (19, 8, [0, 1, 2, 3, 4, 5, 6, 7, 8, 20, 19])]
  | 22 => [
    (2, 10, [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 21]),
    (4, 12, [0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 21]),
    (5, 13, [0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 21]),
    (6, 14, [0, 6, 7, 8, 9, 10, 11, 12, 13, 14, 21]),
    (7, 15, [0, 7, 8, 9, 10, 11, 12, 13, 14, 15, 21]),
    (8, 16, [0, 8, 9, 10, 11, 12, 13, 14, 15, 16, 21]),
    (9, 17, [0, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21]),
    (11, 19, [0, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21]),
    (13, 1, [0, 1, 21, 20, 19, 18, 17, 16, 15, 14, 13]),
    (14, 2, [0, 1, 2, 21, 20, 19, 18, 17, 16, 15, 14]),
    (15, 3, [0, 1, 2, 3, 21, 20, 19, 18, 17, 16, 15]),
    (16, 4, [0, 1, 2, 3, 4, 21, 20, 19, 18, 17, 16]),
    (17, 5, [0, 1, 2, 3, 4, 5, 21, 20, 19, 18, 17]),
    (18, 6, [0, 1, 2, 3, 4, 5, 6, 21, 20, 19, 18]),
    (19, 7, [0, 1, 2, 3, 4, 5, 6, 7, 21, 20, 19]),
    (20, 8, [0, 1, 2, 3, 4, 5, 6, 7, 8, 21, 20])]
  | 23 => [
    (2, 10, [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 22]),
    (3, 11, [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 22]),
    (5, 13, [0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 22]),
    (6, 14, [0, 6, 7, 8, 9, 10, 11, 12, 13, 14, 22]),
    (7, 15, [0, 7, 8, 9, 10, 11, 12, 13, 14, 15, 22]),
    (8, 16, [0, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22]),
    (9, 17, [0, 9, 10, 11, 12, 13, 14, 15, 16, 17, 22]),
    (11, 19, [0, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22]),
    (12, 20, [0, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22]),
    (14, 1, [0, 1, 22, 21, 20, 19, 18, 17, 16, 15, 14]),
    (15, 2, [0, 1, 2, 22, 21, 20, 19, 18, 17, 16, 15]),
    (16, 3, [0, 1, 2, 3, 22, 21, 20, 19, 18, 17, 16]),
    (17, 4, [0, 1, 2, 3, 4, 22, 21, 20, 19, 18, 17]),
    (18, 5, [0, 1, 2, 3, 4, 5, 22, 21, 20, 19, 18]),
    (19, 6, [0, 1, 2, 3, 4, 5, 6, 22, 21, 20, 19]),
    (20, 7, [0, 1, 2, 3, 4, 5, 6, 7, 22, 21, 20]),
    (21, 8, [0, 1, 2, 3, 4, 5, 6, 7, 8, 22, 21])]
  | 24 => [
    (2, 10, [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 23]),
    (3, 11, [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 23]),
    (4, 12, [0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 23]),
    (6, 14, [0, 6, 7, 8, 9, 10, 11, 12, 13, 14, 23]),
    (7, 15, [0, 7, 8, 9, 10, 11, 12, 13, 14, 15, 23]),
    (8, 16, [0, 8, 9, 10, 11, 12, 13, 14, 15, 16, 23]),
    (9, 17, [0, 9, 10, 11, 12, 13, 14, 15, 16, 17, 23]),
    (11, 19, [0, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23]),
    (12, 20, [0, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23]),
    (13, 21, [0, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23]),
    (15, 1, [0, 1, 23, 22, 21, 20, 19, 18, 17, 16, 15]),
    (16, 2, [0, 1, 2, 23, 22, 21, 20, 19, 18, 17, 16]),
    (17, 3, [0, 1, 2, 3, 23, 22, 21, 20, 19, 18, 17]),
    (18, 4, [0, 1, 2, 3, 4, 23, 22, 21, 20, 19, 18]),
    (19, 5, [0, 1, 2, 3, 4, 5, 23, 22, 21, 20, 19]),
    (20, 6, [0, 1, 2, 3, 4, 5, 6, 23, 22, 21, 20]),
    (21, 7, [0, 1, 2, 3, 4, 5, 6, 7, 23, 22, 21]),
    (22, 8, [0, 1, 2, 3, 4, 5, 6, 7, 8, 23, 22])]
  | 25 => [
    (2, 10, [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 24]),
    (3, 11, [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 24]),
    (4, 12, [0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 24]),
    (5, 13, [0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 24]),
    (7, 15, [0, 7, 8, 9, 10, 11, 12, 13, 14, 15, 24]),
    (8, 16, [0, 8, 9, 10, 11, 12, 13, 14, 15, 16, 24]),
    (9, 17, [0, 9, 10, 11, 12, 13, 14, 15, 16, 17, 24]),
    (11, 19, [0, 11, 12, 13, 14, 15, 16, 17, 18, 19, 24]),
    (12, 20, [0, 12, 13, 14, 15, 16, 17, 18, 19, 20, 24]),
    (13, 21, [0, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24]),
    (14, 22, [0, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24]),
    (16, 1, [0, 1, 24, 23, 22, 21, 20, 19, 18, 17, 16]),
    (17, 2, [0, 1, 2, 24, 23, 22, 21, 20, 19, 18, 17]),
    (18, 3, [0, 1, 2, 3, 24, 23, 22, 21, 20, 19, 18]),
    (19, 4, [0, 1, 2, 3, 4, 24, 23, 22, 21, 20, 19]),
    (20, 5, [0, 1, 2, 3, 4, 5, 24, 23, 22, 21, 20]),
    (21, 6, [0, 1, 2, 3, 4, 5, 6, 24, 23, 22, 21]),
    (22, 7, [0, 1, 2, 3, 4, 5, 6, 7, 24, 23, 22]),
    (23, 8, [0, 1, 2, 3, 4, 5, 6, 7, 8, 24, 23])]
  | 26 => [
    (2, 10, [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 25]),
    (3, 11, [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 25]),
    (4, 12, [0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 25]),
    (5, 13, [0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 25]),
    (6, 14, [0, 6, 7, 8, 9, 10, 11, 12, 13, 14, 25]),
    (8, 16, [0, 8, 9, 10, 11, 12, 13, 14, 15, 16, 25]),
    (9, 17, [0, 9, 10, 11, 12, 13, 14, 15, 16, 17, 25]),
    (11, 19, [0, 11, 12, 13, 14, 15, 16, 17, 18, 19, 25]),
    (12, 20, [0, 12, 13, 14, 15, 16, 17, 18, 19, 20, 25]),
    (13, 21, [0, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25]),
    (14, 22, [0, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25]),
    (15, 23, [0, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25]),
    (17, 1, [0, 1, 25, 24, 23, 22, 21, 20, 19, 18, 17]),
    (18, 2, [0, 1, 2, 25, 24, 23, 22, 21, 20, 19, 18]),
    (19, 3, [0, 1, 2, 3, 25, 24, 23, 22, 21, 20, 19]),
    (20, 4, [0, 1, 2, 3, 4, 25, 24, 23, 22, 21, 20]),
    (21, 5, [0, 1, 2, 3, 4, 5, 25, 24, 23, 22, 21]),
    (22, 6, [0, 1, 2, 3, 4, 5, 6, 25, 24, 23, 22]),
    (23, 7, [0, 1, 2, 3, 4, 5, 6, 7, 25, 24, 23]),
    (24, 8, [0, 1, 2, 3, 4, 5, 6, 7, 8, 25, 24])]
  | 27 => [
    (2, 10, [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 26]),
    (3, 11, [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 26]),
    (4, 12, [0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 26]),
    (5, 13, [0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 26]),
    (6, 14, [0, 6, 7, 8, 9, 10, 11, 12, 13, 14, 26]),
    (7, 15, [0, 7, 8, 9, 10, 11, 12, 13, 14, 15, 26]),
    (9, 17, [0, 9, 10, 11, 12, 13, 14, 15, 16, 17, 26]),
    (11, 19, [0, 11, 12, 13, 14, 15, 16, 17, 18, 19, 26]),
    (12, 20, [0, 12, 13, 14, 15, 16, 17, 18, 19, 20, 26]),
    (13, 21, [0, 13, 14, 15, 16, 17, 18, 19, 20, 21, 26]),
    (14, 22, [0, 14, 15, 16, 17, 18, 19, 20, 21, 22, 26]),
    (15, 23, [0, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26]),
    (16, 24, [0, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26]),
    (18, 1, [0, 1, 26, 25, 24, 23, 22, 21, 20, 19, 18]),
    (19, 2, [0, 1, 2, 26, 25, 24, 23, 22, 21, 20, 19]),
    (20, 3, [0, 1, 2, 3, 26, 25, 24, 23, 22, 21, 20]),
    (21, 4, [0, 1, 2, 3, 4, 26, 25, 24, 23, 22, 21]),
    (22, 5, [0, 1, 2, 3, 4, 5, 26, 25, 24, 23, 22]),
    (23, 6, [0, 1, 2, 3, 4, 5, 6, 26, 25, 24, 23]),
    (24, 7, [0, 1, 2, 3, 4, 5, 6, 7, 26, 25, 24]),
    (25, 8, [0, 1, 2, 3, 4, 5, 6, 7, 8, 26, 25])]
  | 28 => [
    (2, 10, [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 27]),
    (3, 11, [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 27]),
    (4, 12, [0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 27]),
    (5, 13, [0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 27]),
    (6, 14, [0, 6, 7, 8, 9, 10, 11, 12, 13, 14, 27]),
    (7, 15, [0, 7, 8, 9, 10, 11, 12, 13, 14, 15, 27]),
    (8, 16, [0, 8, 9, 10, 11, 12, 13, 14, 15, 16, 27]),
    (9, 1, [0, 9, 8, 7, 6, 5, 4, 3, 2, 1, 27]),
    (11, 19, [0, 11, 12, 13, 14, 15, 16, 17, 18, 19, 27]),
    (12, 20, [0, 12, 13, 14, 15, 16, 17, 18, 19, 20, 27]),
    (13, 21, [0, 13, 14, 15, 16, 17, 18, 19, 20, 21, 27]),
    (14, 22, [0, 14, 15, 16, 17, 18, 19, 20, 21, 22, 27]),
    (15, 23, [0, 15, 16, 17, 18, 19, 20, 21, 22, 23, 27]),
    (16, 24, [0, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27]),
    (17, 25, [0, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27]),
    (20, 2, [0, 1, 2, 27, 26, 25, 24, 23, 22, 21, 20]),
    (21, 3, [0, 1, 2, 3, 27, 26, 25, 24, 23, 22, 21]),
    (22, 4, [0, 1, 2, 3, 4, 27, 26, 25, 24, 23, 22]),
    (23, 5, [0, 1, 2, 3, 4, 5, 27, 26, 25, 24, 23]),
    (24, 6, [0, 1, 2, 3, 4, 5, 6, 27, 26, 25, 24]),
    (25, 7, [0, 1, 2, 3, 4, 5, 6, 7, 27, 26, 25]),
    (26, 8, [0, 1, 2, 3, 4, 5, 6, 7, 8, 27, 26])]
  | 29 => [
    (2, 10, [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 28]),
    (3, 11, [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 28]),
    (4, 12, [0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 28]),
    (5, 13, [0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 28]),
    (6, 14, [0, 6, 7, 8, 9, 10, 11, 12, 13, 14, 28]),
    (7, 15, [0, 7, 8, 9, 10, 11, 12, 13, 14, 15, 28]),
    (8, 16, [0, 8, 9, 10, 11, 12, 13, 14, 15, 16, 28]),
    (9, 17, [0, 9, 10, 11, 12, 13, 14, 15, 16, 17, 28]),
    (11, 19, [0, 11, 12, 13, 14, 15, 16, 17, 18, 19, 28]),
    (12, 20, [0, 12, 13, 14, 15, 16, 17, 18, 19, 20, 28]),
    (13, 21, [0, 13, 14, 15, 16, 17, 18, 19, 20, 21, 28]),
    (14, 22, [0, 14, 15, 16, 17, 18, 19, 20, 21, 22, 28]),
    (15, 23, [0, 15, 16, 17, 18, 19, 20, 21, 22, 23, 28]),
    (16, 24, [0, 16, 17, 18, 19, 20, 21, 22, 23, 24, 28]),
    (17, 25, [0, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28]),
    (18, 26, [0, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28]),
    (20, 1, [0, 1, 28, 27, 26, 25, 24, 23, 22, 21, 20]),
    (21, 2, [0, 1, 2, 28, 27, 26, 25, 24, 23, 22, 21]),
    (22, 3, [0, 1, 2, 3, 28, 27, 26, 25, 24, 23, 22]),
    (23, 4, [0, 1, 2, 3, 4, 28, 27, 26, 25, 24, 23]),
    (24, 5, [0, 1, 2, 3, 4, 5, 28, 27, 26, 25, 24]),
    (25, 6, [0, 1, 2, 3, 4, 5, 6, 28, 27, 26, 25]),
    (26, 7, [0, 1, 2, 3, 4, 5, 6, 7, 28, 27, 26])]
  | 30 => [
    (2, 10, [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 29]),
    (3, 11, [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 29]),
    (4, 12, [0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 29]),
    (5, 13, [0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 29]),
    (6, 14, [0, 6, 7, 8, 9, 10, 11, 12, 13, 14, 29]),
    (7, 15, [0, 7, 8, 9, 10, 11, 12, 13, 14, 15, 29]),
    (8, 16, [0, 8, 9, 10, 11, 12, 13, 14, 15, 16, 29]),
    (9, 17, [0, 9, 10, 11, 12, 13, 14, 15, 16, 17, 29]),
    (11, 3, [0, 11, 10, 9, 8, 7, 6, 5, 4, 3, 29]),
    (12, 20, [0, 12, 13, 14, 15, 16, 17, 18, 19, 20, 29]),
    (13, 21, [0, 13, 14, 15, 16, 17, 18, 19, 20, 21, 29]),
    (14, 6, [0, 14, 13, 12, 11, 10, 9, 8, 7, 6, 29]),
    (15, 23, [0, 15, 16, 17, 18, 19, 20, 21, 22, 23, 29]),
    (16, 24, [0, 16, 17, 18, 19, 20, 21, 22, 23, 24, 29]),
    (17, 25, [0, 17, 18, 19, 20, 21, 22, 23, 24, 25, 29]),
    (18, 26, [0, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29]),
    (19, 27, [0, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29]),
    (21, 1, [0, 1, 29, 28, 27, 26, 25, 24, 23, 22, 21]),
    (22, 2, [0, 1, 2, 29, 28, 27, 26, 25, 24, 23, 22]),
    (24, 4, [0, 1, 2, 3, 4, 29, 28, 27, 26, 25, 24]),
    (25, 5, [0, 1, 2, 3, 4, 5, 29, 28, 27, 26, 25]),
    (26, 18, [0, 26, 25, 24, 23, 22, 21, 20, 19, 18, 29]),
    (27, 7, [0, 1, 2, 3, 4, 5, 6, 7, 29, 28, 27]),
    (28, 8, [0, 1, 2, 3, 4, 5, 6, 7, 8, 29, 28])]
  | _ => []

private theorem count_of_disjoint_matches {α : Type} [DecidableEq α]
    (p q : α → Bool) (L R : List α) (M : List (α × α))
    (ndL : L.Nodup) (ndR : R.Nodup)
    (matchL : (M.map Prod.fst).Nodup) (matchR : (M.map Prod.snd).Nodup)
    (valid : ∀ e ∈ M, e.1 ∈ L ∧ e.2 ∈ R ∧ ¬ (p e.1 = true ∧ q e.2 = true)) :
    L.countP p + R.countP q + M.length ≤ L.length + R.length := by
  induction M generalizing L R with
  | nil =>
    have hL := List.countP_le_length (l := L) (p := p)
    have hR := List.countP_le_length (l := R) (p := q)
    simp
    omega
  | cons e tail ih =>
    obtain ⟨inL,inR,forbid⟩ := valid e (by simp)
    obtain ⟨absL, ndL'⟩ := List.nodup_cons.mp matchL
    obtain ⟨absR, ndR'⟩ := List.nodup_cons.mp matchR
    have tailValid (f) (hf : f ∈ tail) :
        f.1 ∈ L.erase e.1 ∧ f.2 ∈ R.erase e.2 ∧ ¬ (p f.1 = true ∧ q f.2 = true) := by
      obtain ⟨l,r,no⟩ := valid f (List.mem_cons_of_mem _ hf)
      exact ⟨ndL.mem_erase_iff.mpr ⟨fun eq => absL (eq ▸ List.mem_map_of_mem hf),l⟩,
        ndR.mem_erase_iff.mpr ⟨fun eq => absR (eq ▸ List.mem_map_of_mem hf),r⟩,no⟩
    have cap := ih (L.erase e.1) (R.erase e.2) (ndL.erase _) (ndR.erase _) ndL' ndR' tailValid
    rw [List.length_erase_of_mem inL, List.length_erase_of_mem inR] at cap
    rw [(List.perm_cons_erase inL).countP_eq p, (List.perm_cons_erase inR).countP_eq q]
    simp only [List.countP_cons, List.length_cons]
    have lpos : 0 < L.length := List.length_pos_of_mem inL
    have rpos : 0 < R.length := List.length_pos_of_mem inR
    by_cases p e.1 = true <;> by_cases q e.2 = true <;> simp_all <;> omega

private def rimEdge (u v : Fin n) : Prop :=
  cycleStep u 1 = v ∨ cycleStep v 1 = u

private def tenJump (u v : Fin n) : Prop :=
  cycleStep u 10 = v ∨ cycleStep v 10 = u

private instance (u v : Fin n) : Decidable (tenJump u v) := by
  unfold tenJump
  infer_instance

private def availableSpokes (u : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun v => decide (v ≠ u ∧ ¬ tenJump u v)

def label (hn : 0 < n) (v : Nat) : Fin n :=
  ⟨v % n, Nat.mod_lt _ hn⟩

private def wordLabels (hn : 0 < n) (word : List Nat) (i : Fin 11) : Fin n :=
  label hn (word[i.val]?.getD 0)

private def validWord (L R x y : Fin n) (word : Fin 11 → Fin n) : Prop :=
  Function.Injective word ∧ ∀ i, let u := word i; let v := word (next i)
    rimEdge u v ∨ u = L ∧ v = x ∨ u = x ∧ v = L ∨
      u = R ∧ v = y ∨ u = y ∧ v = R

private instance (L R x y : Fin n) (word : Fin 11 → Fin n) :
    Decidable (validWord L R x y word) := by
  unfold validWord rimEdge Function.Injective
  infer_instance

private def spokeMatches (n : Nat) (hn : 0 < n) : List (Fin n × Fin n) :=
  (spokeWitnesses n).map fun (x,y,_) => (label hn x, label hn y)

private def validSpokes (n : Nat) (lo : 12 ≤ n) : Prop :=
  let L : Fin n := ⟨0,by omega⟩
  let R : Fin n := ⟨n - 1,by omega⟩
  let M := spokeMatches n (by omega)
  (M.map Prod.fst).Nodup ∧ (M.map Prod.snd).Nodup ∧
    (spokeWitnesses n).all (fun (x,y,word) =>
      let i := label (by omega : 0 < n) x
      let j := label (by omega : 0 < n) y
      decide (i ∈ availableSpokes L ∧ j ∈ availableSpokes R ∧
        validWord L R i j (wordLabels (by omega) word))) = true ∧
    (availableSpokes L).length + (availableSpokes R).length ≤ n + M.length

private instance (n : Nat) (lo : 12 ≤ n) : Decidable (validSpokes n lo) := by
  unfold validSpokes
  infer_instance

section
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem spokeWitnesses12 : validSpokes 12 (by decide) := by decide +kernel
private theorem spokeWitnesses13 : validSpokes 13 (by decide) := by decide +kernel
private theorem spokeWitnesses14 : validSpokes 14 (by decide) := by decide +kernel
private theorem spokeWitnesses15 : validSpokes 15 (by decide) := by decide +kernel
private theorem spokeWitnesses16 : validSpokes 16 (by decide) := by decide +kernel
private theorem spokeWitnesses17 : validSpokes 17 (by decide) := by decide +kernel
private theorem spokeWitnesses18 : validSpokes 18 (by decide) := by decide +kernel
private theorem spokeWitnesses19 : validSpokes 19 (by decide) := by decide +kernel
private theorem spokeWitnesses20 : validSpokes 20 (by decide) := by decide +kernel
private theorem spokeWitnesses21 : validSpokes 21 (by decide) := by decide +kernel
private theorem spokeWitnesses22 : validSpokes 22 (by decide) := by decide +kernel
private theorem spokeWitnesses23 : validSpokes 23 (by decide) := by decide +kernel
private theorem spokeWitnesses24 : validSpokes 24 (by decide) := by decide +kernel
private theorem spokeWitnesses25 : validSpokes 25 (by decide) := by decide +kernel
private theorem spokeWitnesses26 : validSpokes 26 (by decide) := by decide +kernel
private theorem spokeWitnesses27 : validSpokes 27 (by decide) := by decide +kernel
private theorem spokeWitnesses28 : validSpokes 28 (by decide) := by decide +kernel
private theorem spokeWitnesses29 : validSpokes 29 (by decide) := by decide +kernel
private theorem spokeWitnesses30 : validSpokes 30 (by decide) := by decide +kernel

private theorem spoke_witnesses_correct (q : Fin 31) (lo : 12 ≤ q.val) : validSpokes q.val lo := by
  have cases : q.val = 12 ∨ q.val = 13 ∨ q.val = 14 ∨ q.val = 15 ∨ q.val = 16 ∨ q.val = 17 ∨ q.val = 18 ∨ q.val = 19 ∨ q.val = 20 ∨ q.val = 21 ∨ q.val = 22 ∨ q.val = 23 ∨ q.val = 24 ∨ q.val = 25 ∨ q.val = 26 ∨ q.val = 27 ∨ q.val = 28 ∨ q.val = 29 ∨ q.val = 30 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have eq : q = ⟨12, by decide⟩ := Fin.ext h
    subst q
    exact spokeWitnesses12
  · have eq : q = ⟨13, by decide⟩ := Fin.ext h
    subst q
    exact spokeWitnesses13
  · have eq : q = ⟨14, by decide⟩ := Fin.ext h
    subst q
    exact spokeWitnesses14
  · have eq : q = ⟨15, by decide⟩ := Fin.ext h
    subst q
    exact spokeWitnesses15
  · have eq : q = ⟨16, by decide⟩ := Fin.ext h
    subst q
    exact spokeWitnesses16
  · have eq : q = ⟨17, by decide⟩ := Fin.ext h
    subst q
    exact spokeWitnesses17
  · have eq : q = ⟨18, by decide⟩ := Fin.ext h
    subst q
    exact spokeWitnesses18
  · have eq : q = ⟨19, by decide⟩ := Fin.ext h
    subst q
    exact spokeWitnesses19
  · have eq : q = ⟨20, by decide⟩ := Fin.ext h
    subst q
    exact spokeWitnesses20
  · have eq : q = ⟨21, by decide⟩ := Fin.ext h
    subst q
    exact spokeWitnesses21
  · have eq : q = ⟨22, by decide⟩ := Fin.ext h
    subst q
    exact spokeWitnesses22
  · have eq : q = ⟨23, by decide⟩ := Fin.ext h
    subst q
    exact spokeWitnesses23
  · have eq : q = ⟨24, by decide⟩ := Fin.ext h
    subst q
    exact spokeWitnesses24
  · have eq : q = ⟨25, by decide⟩ := Fin.ext h
    subst q
    exact spokeWitnesses25
  · have eq : q = ⟨26, by decide⟩ := Fin.ext h
    subst q
    exact spokeWitnesses26
  · have eq : q = ⟨27, by decide⟩ := Fin.ext h
    subst q
    exact spokeWitnesses27
  · have eq : q = ⟨28, by decide⟩ := Fin.ext h
    subst q
    exact spokeWitnesses28
  · have eq : q = ⟨29, by decide⟩ := Fin.ext h
    subst q
    exact spokeWitnesses29
  · have eq : q = ⟨30, by decide⟩ := Fin.ext h
    subst q
    exact spokeWitnesses30

end

theorem no_ten_jump {G : Graph n} (hn : 12 ≤ n)
    (rim : ∀ i, G.Adj i (cycleStep i 1)) (avoid : ¬ ContainsC11 G) (i : Fin n) :
    ¬ G.Adj i (cycleStep i 10) := by
  intro h
  let P := G.path_along_cycle id (fun _ _ h => h) rim i (l := 10) (by omega)
  exact avoid (containsC11_of_ten_path P (G.symmetric h))

private theorem degree_eq_count_available {G : Graph n} (lo : 12 ≤ n)
    (rim : ∀ i, G.Adj i (cycleStep i 1)) (avoid : ¬ ContainsC11 G) (x : Fin n) :
    G.degreeIn (List.finRange n) x = (availableSpokes x).countP (fun i => by
      classical exact decide (G.Adj x i)) := by
  classical
  rw [availableSpokes, List.countP_filter, Graph.degreeIn]
  apply List.countP_congr
  intro i _
  by_cases h : G.Adj x i
  · have ne : i ≠ x := fun eq => G.loopless x (eq ▸ h)
    have no : ¬ tenJump x i := by
      rintro (direct | reverse)
      · exact no_ten_jump lo rim avoid x (direct.symm ▸ h)
      · exact no_ten_jump lo rim avoid i (reverse.symm ▸ G.symmetric h)
    simp [h,ne,no]
  · simp [h]

private theorem adjacent_degree_bound {G : Graph n} (lo : 12 ≤ n) (hi : n ≤ 30)
    (rim : ∀ i, G.Adj i (cycleStep i 1)) (avoid : ¬ ContainsC11 G) :
    G.degreeIn (List.finRange n) ⟨0,by omega⟩ +
      G.degreeIn (List.finRange n) ⟨n-1,by omega⟩ ≤ n := by
  classical
  let L : Fin n := ⟨0,by omega⟩
  let R : Fin n := ⟨n-1,by omega⟩
  let M := spokeMatches n (by omega)
  obtain ⟨ndL, ndR, pairs, size⟩ := spoke_witnesses_correct ⟨n,by omega⟩ lo
  have compatible (e : Fin n × Fin n) (mem : e ∈ M) :
      e.1 ∈ availableSpokes L ∧ e.2 ∈ availableSpokes R ∧
        ¬ (decide (G.Adj L e.1) = true ∧ decide (G.Adj R e.2) = true) := by
    obtain ⟨⟨x,y,word⟩,hw,rfl⟩ := List.mem_map.mp mem
    obtain ⟨hL,hR,valid⟩ := of_decide_eq_true (List.all_eq_true.mp pairs _ hw)
    refine ⟨hL,hR,?_⟩
    rintro ⟨left,right⟩
    apply avoid
    refine ⟨_,valid.1,?_⟩
    intro i
    rcases valid.2 i with (h | h) | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact h ▸ rim _
    · exact G.symmetric (h ▸ rim _)
    · rw [h₁,h₂]
      exact of_decide_eq_true left
    · rw [h₁,h₂]
      exact G.symmetric (of_decide_eq_true left)
    · rw [h₁,h₂]
      exact of_decide_eq_true right
    · rw [h₁,h₂]
      exact G.symmetric (of_decide_eq_true right)
  have cap := count_of_disjoint_matches (fun i => decide (G.Adj L i)) (fun i => decide (G.Adj R i))
    (availableSpokes L) (availableSpokes R) M ((List.nodup_finRange n).filter _)
    ((List.nodup_finRange n).filter _) ndL ndR compatible
  rw [← degree_eq_count_available lo rim avoid L, ← degree_eq_count_available lo rim avoid R] at cap
  change (availableSpokes L).length + (availableSpokes R).length ≤ n + M.length at size
  change G.degreeIn _ L + G.degreeIn _ R ≤ n
  omega

theorem spanning_surjective (f : Fin n → Fin n) (hf : Function.Injective f) :
    ∀ v, ∃ i, f i = v := by
  intro v
  apply Classical.byContradiction
  intro no
  have sub : v :: (List.finRange n).map f ⊆ List.finRange n := fun u _ => List.mem_finRange u
  have nd : ((List.finRange n).map f).Nodup :=
    (List.nodup_finRange n).map _ (fun _ _ h e => h (hf e))
  have absent : v ∉ (List.finRange n).map f := by
    intro h
    obtain ⟨i,_,e⟩ := List.mem_map.mp h
    exact no ⟨i,e⟩
  have count := (List.nodup_cons.mpr ⟨absent,nd⟩).length_le_of_subset sub
  simp at count
  omega

private theorem spanning_labels_perm (f : Fin n → Fin n) (inj : Function.Injective f) :
    ((List.finRange n).map f).Perm (List.finRange n) := by
  apply (List.perm_ext_iff_of_nodup
    ((List.nodup_finRange n).map _ (fun _ _ h e => h (inj e))) (List.nodup_finRange n)).mpr
  intro v
  simp only [List.mem_finRange, iff_true]
  obtain ⟨i,e⟩ := spanning_surjective f inj v
  exact List.mem_map.mpr ⟨i,List.mem_finRange i,e⟩

theorem Graph.edgeCount_of_spanning_labels (G : Graph n) (f : Fin n → Fin n)
    (hf : Function.Injective f) : (G.induced f).edgeCount = G.edgeCount := by
  rw [← (G.induced f).edgeCountIn_finRange, G.edgeCountIn_induced f,
    G.edgeCountIn_perm (spanning_labels_perm f hf), G.edgeCountIn_finRange]

abbrev outsideVertex {n : Nat} (vertex : Fin n) : List (Fin n) :=
  (List.finRange n).erase vertex

theorem mem_outsideVertex {n} {v w : Fin n} : w ∈ outsideVertex v ↔ w ≠ v := by
  simp [(List.nodup_finRange n).mem_erase_iff]

theorem map_inList_finRange (xs : List α) :
    (List.finRange xs.length).map (inList xs) = xs := by
  apply List.ext_get (by simp)
  intro i hi hj
  apply Eq.trans (List.getElem_map ..)
  rw [List.getElem_finRange]
  rfl

private theorem Graph.degreeIn_spanning_labels (G : Graph n)
    (f : Fin n → Fin n) (inj : Function.Injective f) (i : Fin n) :
    (G.induced f).degreeIn (List.finRange n) i = G.degreeIn (List.finRange n) (f i) := by
  classical
  rw [Graph.degreeIn, Graph.degreeIn, ← (spanning_labels_perm f inj).countP_eq
    (fun y => decide (G.Adj (f i) y)), List.countP_map]
  rfl

private theorem edgeCount_le_quarter_of_rim {G : Graph n} (lo : 12 ≤ n) (hi : n ≤ 30)
    (rim : ∀ i, G.Adj i (cycleStep i 1)) (avoid : ¬ ContainsC11 G) :
    G.edgeCount ≤ n * n / 4 := by
  let degree := G.degreeIn (List.finRange n)
  have localBound (i : Fin n) : degree i + degree (cycleStep i 1) ≤ n := by
    let labels (j : Fin n) := cycleStep (cycleStep i 1) j.val
    have hinj : Function.Injective labels := cycleRotation_injective _
    let H := G.induced labels
    have no : ¬ ContainsC11 H := fun cycle => avoid (containsC11_of_induced labels hinj cycle)
    have hrim (j : Fin n) : H.Adj j (cycleStep j 1) := by
      change G.Adj (labels j) (labels (cycleStep j 1))
      have comm : labels (cycleStep j 1) = cycleStep (labels j) 1 := by
        apply Fin.ext
        let a := cycleStep i 1
        change (a.val + (j.val + 1) % n) % n = ((a.val + j.val) % n + 1) % n
        rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
      rw [comm]
      exact rim _
    have cap := adjacent_degree_bound lo hi hrim no
    rw [Graph.degreeIn_spanning_labels G labels hinj, Graph.degreeIn_spanning_labels G labels hinj] at cap
    have first : labels ⟨0,by omega⟩ = cycleStep i 1 :=
      Fin.ext (Nat.mod_eq_of_lt (cycleStep i 1).isLt)
    have last : labels ⟨n-1,by omega⟩ = i := by
      simp [labels, cycleStep_add, show 1 + (n - 1) = n by omega, cycleStep_period]
    rw [first,last] at cap
    exact Nat.add_comm (degree i) (degree (cycleStep i 1)) ▸ cap
  have adjBounds (xs : List (Fin n)) :
      (xs.map (fun i => degree i + degree (cycleStep i 1))).sum ≤ xs.length * n := by
    induction xs with
    | nil => simp
    | cons i rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      have h := localBound i
      omega
  have sums (xs : List (Fin n)) :
      (xs.map (fun i => degree i + degree (cycleStep i 1))).sum =
        (xs.map degree).sum + ((xs.map (fun i => cycleStep i 1)).map degree).sum := by
    induction xs with
    | nil => rfl
    | cons i rest ih => simp only [List.map_cons, List.sum_cons,ih]; omega
  have succInj : Function.Injective (fun i : Fin n => cycleStep i 1) := by
    intro i j eq
    have same := congrArg (fun z => cycleStep z (n - 1)) eq
    simpa only [cycleStep_add, show 1 + (n - 1) = n by omega, cycleStep_period] using same
  have sameDegreeSum := ((spanning_labels_perm _ succInj).map degree).sum_nat
  have count := adjBounds (List.finRange n)
  rw [sums, sameDegreeSum, List.length_finRange] at count
  have handshake := G.degree_sum (List.finRange n)
  rw [G.edgeCountIn_finRange] at handshake
  change ((List.finRange n).map degree).sum = _ at handshake
  omega

theorem edgeCount_le_quarter_of_hamiltonian {G : Graph n} (lo : 12 ≤ n) (hi : n ≤ 30)
    (cycle : Fin n → Fin n) (inj : Function.Injective cycle)
    (rim : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1))) (avoid : ¬ ContainsC11 G) :
    G.edgeCount ≤ n * n / 4 := by
  rw [← Graph.edgeCount_of_spanning_labels G cycle inj]
  exact edgeCount_le_quarter_of_rim lo hi rim (fun h => avoid (containsC11_of_induced cycle inj h))

/-- In an even Hamiltonian cycle, a nonbipartite graph has a same-parity
chord. With a cyclic shift its shorter arc starts at zero. -/
theorem Graph.normalized_hamiltonian_cycle {G : Graph n} (hn : 10 ≤ n) (even : n % 2 = 0)
    (nonbipartite : ¬ G.Bipartite) (cycle : Fin n → Fin n) (hinj : Function.Injective cycle)
    (edges : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1))) :
    ∃ labels : Fin n → Fin n, Function.Injective labels ∧
      (∀ i, G.Adj (labels i) (labels (cycleStep i 1))) ∧
      ∃ jump : Fin n, 2 ≤ jump.val ∧ jump.val ≤ n / 2 ∧ jump.val % 2 = 0 ∧
        G.Adj (labels ⟨0,by omega⟩) (labels jump) := by
  classical
  obtain ⟨x,y,edge,same⟩ : ∃ x y : Fin n, G.Adj (cycle x) (cycle y) ∧ x.val % 2 = y.val % 2 := by
    apply Classical.byContradiction
    intro no
    have covers := spanning_surjective cycle hinj
    let label (v : Fin n) := Classical.choose (covers v)
    have label_spec (v : Fin n) : cycle (label v) = v := Classical.choose_spec (covers v)
    apply nonbipartite
    refine ⟨fun v => decide ((label v).val % 2 = 0),?_⟩
    intro u v h eq
    have hpar : (label u).val % 2 = (label v).val % 2 := by
      have equiv := Bool.eq_iff_iff.mp eq
      simp only [decide_eq_true_eq] at equiv
      omega
    apply no
    refine ⟨label u,label v,?_,hpar⟩
    rwa [label_spec,label_spec]
  have distinct : x ≠ y := fun eq => G.loopless (cycle x) (eq ▸ edge)
  obtain ⟨a,b,ab,par,h⟩ : ∃ a b : Fin n, a.val < b.val ∧ a.val % 2 = b.val % 2 ∧ G.Adj (cycle a) (cycle b) := by
    by_cases less : x.val < y.val
    · exact ⟨x,y,less,same,edge⟩
    · have gt : y.val < x.val := by
        have ne := fun e : x.val = y.val => distinct (Fin.ext e)
        omega
      exact ⟨y,x,gt,same.symm,G.symmetric edge⟩
  let d := b.val - a.val
  have da : a.val + d = b.val := by dsimp [d]; omega
  have parity : d % 2 = 0 := by dsimp [d]; omega
  have rotate (u v : Fin n) (gap : Nat) (small : gap ≤ n / 2) (large : 2 ≤ gap)
      (evenGap : gap % 2 = 0) (destination : cycleStep u gap = v)
      (adjacent : G.Adj (cycle u) (cycle v)) :
      ∃ labels : Fin n → Fin n, Function.Injective labels ∧
        (∀ i, G.Adj (labels i) (labels (cycleStep i 1))) ∧
        ∃ jump : Fin n, 2 ≤ jump.val ∧ jump.val ≤ n / 2 ∧ jump.val % 2 = 0 ∧
          G.Adj (labels ⟨0,by omega⟩) (labels jump) := by
    let labels := cycle ∘ fun j : Fin n => cycleStep u j.val
    refine ⟨labels,hinj.comp (cycleRotation_injective u),?_,⟨gap,by omega⟩,large,small,evenGap,?_⟩
    · intro j
      change G.Adj (cycle (cycleStep u j.val)) (cycle (cycleStep u ((j.val + 1) % n)))
      have eq : cycleStep u ((j.val + 1) % n) = cycleStep (cycleStep u j.val) 1 := by
        apply Fin.ext
        change (u.val + (j.val + 1) % n) % n = ((u.val + j.val) % n + 1) % n
        rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
      rw [eq]
      exact edges _
    · change G.Adj (cycle (cycleStep u 0)) (cycle (cycleStep u gap))
      have zero : cycleStep u 0 = u := Fin.ext (Nat.mod_eq_of_lt u.isLt)
      rwa [zero,destination]
  by_cases hshort : d ≤ n / 2
  · have destination : cycleStep a d = b := by
      apply Fin.ext
      change (a.val + d) % n = b.val
      rw [da,Nat.mod_eq_of_lt b.isLt]
    exact rotate a b d hshort (by dsimp [d] at *; omega) parity destination h
  · have destination : cycleStep b (n - d) = a := by
      apply Fin.ext
      change (b.val + (n - d)) % n = a.val
      rw [show b.val + (n - d) = a.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
    exact rotate b a (n - d) (by omega) (by have := b.isLt; omega)
      (by omega) destination (G.symmetric h)


end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option Elab.async false

private def orderedEdge (u v : Fin n) : Fin n × Fin n :=
  if u < v then (u,v) else (v,u)

def rimPair (e : Fin n × Fin n) : Bool :=
  decide (cycleStep e.1 1 = e.2 ∨ cycleStep e.2 1 = e.1)

private def tenJumpPair (e : Fin n × Fin n) : Bool :=
  decide (cycleStep e.1 10 = e.2 ∨ cycleStep e.2 10 = e.1)

def chordPairs (n : Nat) :=
  (edgePairs n).filter fun e => !rimPair e && !tenJumpPair e

theorem Graph.no_ten_jump_pair {G : Graph n} (hn : 12 ≤ n)
    (rim : ∀ i, G.Adj i (cycleStep i 1)) (avoid : ¬ ContainsC11 G) (i : Fin n) :
    ¬ G.Adj i (cycleStep i 10) := by
  intro h
  let P := G.path_along_cycle id (fun _ _ h => h) rim i (l := 10) (by omega)
  exact avoid (containsC11_of_ten_path P (G.symmetric h))

private theorem Graph.present_on_rim {G : Graph n} (rim : ∀ i, G.Adj i (cycleStep i 1))
    {e : Fin n × Fin n} (h : rimPair e = true) : G.Adj e.1 e.2 := by
  rcases of_decide_eq_true h with direct | reverse
  · exact direct ▸ rim e.1
  · exact G.symmetric (reverse ▸ rim e.2)

private theorem Graph.absent_jump {G : Graph n} (hn : 12 ≤ n) (rim : ∀ i, G.Adj i (cycleStep i 1))
    (avoid : ¬ ContainsC11 G) {e : Fin n × Fin n} (h : tenJumpPair e = true) : ¬ G.Adj e.1 e.2 := by
  intro he
  rcases of_decide_eq_true h with direct | reverse
  · exact Graph.no_ten_jump_pair (G := G) hn rim avoid e.1 (direct.symm ▸ he)
  · exact Graph.no_ten_jump_pair (G := G) hn rim avoid e.2 (reverse.symm ▸ G.symmetric he)

theorem Graph.edgeCount_of_rim_and_chords {G : Graph n} (hn : 12 ≤ n)
    (rim : ∀ i, G.Adj i (cycleStep i 1)) (avoid : ¬ ContainsC11 G) :
    G.edgeCount = (edgePairs n).countP rimPair +
      (chordPairs n).countP (fun e => by classical exact decide (G.Adj e.1 e.2)) := by
  classical
  unfold Graph.edgeCount chordPairs
  rw [List.countP_filter]
  have partition (edges : List (Fin n × Fin n)) :
      edges.countP (fun e => decide (G.Adj e.1 e.2)) = edges.countP rimPair +
      edges.countP (fun e => decide (G.Adj e.1 e.2) && (!rimPair e && !tenJumpPair e)) := by
    induction edges with
    | nil => rfl
    | cons e edges ih =>
      simp only [List.countP_cons, ih]
      cases hr : rimPair e
      · cases hj : tenJumpPair e
        · simp [Nat.add_assoc]
        · simp [Graph.absent_jump (G := G) hn rim avoid hj]
      · simp [Graph.present_on_rim (G := G) rim hr]
        omega
  exact partition _

private theorem Graph.adj_orderedEdge {G : Graph n} {u v : Fin n} :
    G.Adj (orderedEdge u v).1 (orderedEdge u v).2 ↔ G.Adj u v := by
  by_cases h : u < v
  · simp [orderedEdge,h]
  · simp only [orderedEdge,h,ite_false]
    exact ⟨G.symmetric,G.symmetric⟩

/-- A table entry gives the eleven distinct vertices of a cycle all of
whose non-rim edges occur in the forbidden set. -/
def validChordWord (chords : List (Fin n × Fin n)) (word : Fin 11 → Fin n) : Prop :=
  Function.Injective word ∧ ∀ i, let edge := orderedEdge (word i) (word (next i))
    rimPair edge = true ∨ edge ∈ chords

theorem Graph.forbidden_chords_of_word {G : Graph n}
    (rim : ∀ i, G.Adj i (cycleStep i 1)) (avoid : ¬ ContainsC11 G)
    (word : Fin 11 → Fin n) (chords : List (Fin n × Fin n))
    (valid : validChordWord chords word) : ¬ ∀ e ∈ chords, G.Adj e.1 e.2 := by
  intro all
  apply avoid
  refine ⟨word,valid.1,fun i => (Graph.adj_orderedEdge (G := G)).mp ?_⟩
  exact (valid.2 i).elim (Graph.present_on_rim (G := G) rim) (all _)

def listChordWord (chords : List (Fin n × Fin n)) (word : List (Fin n)) : Bool :=
  if len : word.length  = 11 then
    decide word.Nodup && (List.finRange 11).all fun i =>
      let edge := orderedEdge
        (word[i.val]'(len.symm ▸ i.isLt)) (word[(next i).val]'(len.symm ▸ (next i).isLt))
      rimPair edge || chords.contains edge
  else false

theorem listChordWord_sound {chords : List (Fin n × Fin n)} {word : List (Fin n)}
    (valid : listChordWord chords word = true) : ∃ labels, validChordWord chords labels := by
  unfold listChordWord at valid
  split at valid
  · rename_i length
    obtain ⟨distinct, sides⟩ := Bool.and_eq_true_iff.mp valid
    refine ⟨fun i => word[i.val]'(length.symm ▸ i.isLt),?_,?_⟩
    · intro i j eq
      exact Fin.ext ((of_decide_eq_true distinct : word.Nodup).eq_of_getElem_eq _ _ eq)
    · intro i
      have check := List.all_eq_true.mp sides i (List.mem_finRange i)
      simpa only [Bool.or_eq_true_iff, List.contains_iff_mem] using check
  · contradiction

def directions (e : Fin n × Fin n) : List (Fin n × Fin n) :=
  [e,(e.2,e.1)]

/-- Both arcs are included when they fit in a eleven-cycle with at least
two chords. A zero-length arc is a single vertex. -/
def shortArcs (a b : Fin n) : List (Nat × Fin n × Bool) :=
  let fwd := (b.val + n - a.val) % n
  let rev := (a.val + n - b.val) % n
  (if fwd ≤ 9 then [(fwd,a,false)] else []) ++ (if rev ≤ 9 then [(rev,b,true)] else [])

def arcLabels (arc : Nat × Fin n × Bool) : List (Fin n) :=
  let labels := (List.range (arc.1 + 1)).map (cycleStep arc.2.1)
  if arc.2.2 then labels.reverse else labels

def pairWord (a b : Fin n × Fin n) : Bool :=
  (directions a).any fun x => (directions b).any fun y =>
    (shortArcs x.2 y.1).any fun p => (shortArcs y.2 x.1).any fun q =>
      p.1 + q.1 == 9 && listChordWord [a,b] (arcLabels p ++ arcLabels q)

theorem pairWord_sound {a b : Fin n × Fin n} (word : pairWord a b = true) :
    ∃ labels, validChordWord [a,b] labels := by
  obtain ⟨x, _, w⟩ := List.any_eq_true.mp word
  obtain ⟨y, _, w⟩ := List.any_eq_true.mp w
  obtain ⟨p, _, w⟩ := List.any_eq_true.mp w
  obtain ⟨q, _, w⟩ := List.any_eq_true.mp w
  exact listChordWord_sound (Bool.and_eq_true_iff.mp w).2

section
variable {E : Type}
theorem edge_count_of_pairwise (present : E → Bool) (pair : E → E → Bool)
    (sound : ∀ a b, pair a b = true → present a = true → present b = false)
    (xs : List E) (good : xs.Pairwise (fun a b => pair a b = true)) : xs.countP present ≤ 1 := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp good
    cases h : present x
    · simpa [List.countP_cons,h] using ih tail
    · have zero : rest.countP present = 0 := List.countP_eq_zero.mpr fun y hy eq => by
        rw [sound x y (first y hy) h] at eq
        contradiction
      simp [h,zero]

end

def remainingRimChords (n : Nat) (jump : Option (Fin n × Fin n)) :
    List (Fin n × Fin n) :=
  match jump with
  | none => chordPairs n
  | some edge => (chordPairs n).filter fun e => e != edge && !pairWord edge e

theorem edgePairs_nodup (n : Nat) : (edgePairs n).Nodup := by
  unfold edgePairs List.Nodup
  refine List.pairwise_flatMap.mpr ⟨?_, (List.nodup_finRange n).imp ?_⟩
  · intro u _
    apply List.pairwise_map.mpr
    exact ((List.nodup_finRange n).filter _).imp (fun hnt he => hnt (congrArg Prod.snd he))
  · intro u v hne x hx y hy he
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
    exact hne (congrArg Prod.fst he)

set_option maxHeartbeats 2400000 in
private def chordPackingData : Nat → Nat → List Nat
  | 26, 2 => [
      624, 415, 0, 598, 414, 0, 597, 390, 0, 572, 413, 0, 571, 387, 0, 570, 363, 0, 546, 412, 0, 545, 386, 0, 544, 364, 0, 543, 336, 0, 520, 411,
      0, 519, 385, 0, 518, 359, 0, 517, 337, 0, 516, 309, 0, 494, 410, 0, 493, 384, 0, 492, 358, 0, 491, 338, 0, 490, 310, 0, 489, 282, 0, 468,
      409, 0, 467, 383, 0, 466, 357, 0, 465, 331, 0, 464, 311, 0, 463, 283, 0, 462, 255, 0, 442, 408, 0, 441, 382, 0, 440, 356, 0, 439, 330, 0,
      438, 312, 0, 437, 284, 0, 436, 256, 0, 435, 228, 0, 388, 354, 0, 381, 201, 0, 361, 327, 0, 360, 301, 0, 355, 229, 0, 334, 300, 0, 333, 274,
      0, 332, 248, 0, 329, 257, 0, 328, 202, 0, 307, 273, 0, 306, 247, 0, 305, 221, 0, 304, 195, 0, 303, 285, 0, 302, 230, 0, 280, 246, 0, 279,
      234, 0, 278, 194, 0, 277, 168, 0, 276, 258, 0, 275, 203, 0, 253, 219, 0, 252, 207, 0, 251, 167, 0, 250, 141, 0, 249, 231, 0, 226, 208, 0,
      225, 180, 0, 224, 140, 0, 223, 114, 0, 222, 204, 0, 220, 175, 0, 199, 181, 0, 198, 153, 0, 197, 113, 0, 196, 87, 0, 193, 148, 0, 192, 174,
      0, 182, 123, 0, 177, 143, 0, 176, 142, 0, 172, 154, 0, 171, 126, 0, 170, 86, 0, 169, 60, 0, 166, 121, 0, 165, 147, 0, 156, 122, 0, 155,
      96, 0, 150, 116, 0, 149, 115, 0, 145, 127, 0, 144, 99, 0, 139, 94, 0, 138, 120, 0, 130, 88, 0, 129, 95, 0, 128, 69, 0, 118, 100, 0,
      117, 72, 0, 112, 67, 0, 111, 93, 0, 104, 62, 0, 103, 61, 0, 102, 68, 0, 101, 59, 0, 91, 73, 0, 90, 31, 0, 89, 5, 0, 85, 40,
      0, 84, 66, 0, 78, 36, 0, 77, 43, 0, 76, 42, 0, 75, 41, 0, 74, 32, 0, 64, 46, 0, 63, 18, 0, 58, 13, 0, 57, 39, 0, 52,
      10, 0, 51, 9, 0, 50, 16, 0, 49, 15, 0, 48, 14, 0]
  | 26, 4 => [
      624, 415, 0, 598, 414, 0, 597, 390, 0, 572, 413, 0, 571, 387, 0, 570, 363, 0, 546, 412, 0, 545, 386, 0, 544, 364, 0, 543, 336, 0, 520, 411,
      0, 519, 385, 0, 518, 359, 0, 517, 337, 0, 516, 309, 0, 494, 410, 0, 493, 384, 0, 492, 358, 0, 491, 332, 0, 490, 310, 0, 489, 282, 0, 468,
      409, 0, 467, 383, 0, 466, 357, 0, 465, 331, 0, 464, 305, 0, 463, 283, 0, 462, 255, 0, 442, 408, 0, 441, 382, 0, 440, 356, 0, 439, 330, 0,
      438, 312, 0, 437, 278, 0, 436, 256, 0, 435, 228, 0, 388, 354, 0, 381, 201, 0, 361, 327, 0, 360, 301, 0, 355, 229, 0, 334, 300, 0, 333, 274,
      0, 329, 170, 0, 328, 202, 0, 307, 273, 0, 306, 247, 0, 304, 286, 0, 303, 285, 0, 302, 143, 0, 280, 246, 0, 279, 234, 0, 277, 259, 0, 276,
      258, 0, 275, 116, 0, 253, 219, 0, 252, 207, 0, 251, 167, 0, 250, 232, 0, 249, 231, 0, 248, 95, 0, 226, 208, 0, 225, 180, 0, 224, 140, 0,
      223, 205, 0, 222, 204, 0, 221, 68, 0, 220, 175, 0, 199, 181, 0, 198, 153, 0, 197, 113, 0, 196, 178, 0, 195, 177, 0, 194, 41, 0, 193, 148,
      0, 192, 174, 0, 182, 123, 0, 172, 154, 0, 171, 126, 0, 169, 151, 0, 168, 150, 0, 166, 121, 0, 165, 147, 0, 156, 114, 0, 155, 96, 0, 145,
      127, 0, 144, 99, 0, 142, 124, 0, 141, 69, 0, 139, 94, 0, 138, 120, 0, 130, 88, 0, 129, 87, 0, 128, 86, 0, 118, 100, 0, 117, 58, 0,
      115, 70, 0, 112, 67, 0, 111, 93, 0, 104, 62, 0, 103, 61, 0, 102, 60, 0, 101, 59, 0, 91, 73, 0, 90, 45, 0, 85, 40, 0, 84, 66,
      0, 78, 36, 0, 77, 43, 0, 76, 42, 0, 75, 33, 0, 74, 32, 0, 63, 18, 0, 57, 12, 0, 52, 10, 0, 51, 9, 0, 50, 16, 0, 49,
      15, 0, 48, 6, 0, 46, 37, 0, 31, 13, 0]
  | 26, 6 => [
      624, 415, 0, 598, 414, 0, 597, 388, 0, 572, 413, 0, 571, 387, 0, 570, 361, 0, 546, 412, 0, 545, 386, 0, 544, 364, 0, 543, 334, 0, 520, 411,
      0, 519, 385, 0, 518, 359, 0, 517, 337, 0, 516, 307, 0, 494, 410, 0, 493, 384, 0, 492, 358, 0, 491, 338, 0, 490, 310, 0, 489, 280, 0, 468,
      409, 0, 467, 383, 0, 466, 357, 0, 465, 331, 0, 464, 311, 0, 463, 283, 0, 462, 253, 0, 442, 408, 0, 441, 382, 0, 440, 356, 0, 439, 330, 0,
      438, 312, 0, 437, 284, 0, 436, 256, 0, 435, 226, 0, 381, 172, 0, 360, 301, 0, 355, 229, 0, 354, 147, 0, 333, 274, 0, 332, 248, 0, 329, 257,
      0, 328, 202, 0, 327, 120, 0, 306, 247, 0, 305, 221, 0, 304, 286, 0, 303, 285, 0, 302, 230, 0, 300, 93, 0, 279, 234, 0, 278, 194, 0, 277,
      259, 0, 276, 258, 0, 275, 203, 0, 273, 64, 0, 252, 207, 0, 251, 167, 0, 250, 232, 0, 249, 231, 0, 246, 39, 0, 225, 180, 0, 224, 140, 0,
      223, 205, 0, 222, 204, 0, 220, 175, 0, 219, 12, 0, 208, 199, 0, 198, 153, 0, 197, 113, 0, 196, 178, 0, 195, 177, 0, 193, 148, 0, 182, 123,
      0, 181, 139, 0, 176, 142, 0, 171, 126, 0, 170, 86, 0, 169, 151, 0, 168, 150, 0, 166, 121, 0, 156, 122, 0, 155, 96, 0, 154, 145, 0, 144,
      85, 0, 143, 59, 0, 130, 88, 0, 129, 95, 0, 128, 94, 0, 127, 118, 0, 117, 72, 0, 115, 97, 0, 114, 69, 0, 112, 67, 0, 104, 70, 0,
      103, 61, 0, 102, 68, 0, 101, 42, 0, 100, 58, 0, 90, 45, 0, 89, 5, 0, 87, 15, 0, 78, 36, 0, 77, 43, 0, 76, 34, 0, 75, 33,
      0, 73, 31, 0, 63, 18, 0, 52, 10, 0, 51, 9, 0, 50, 8, 0, 48, 14, 0, 47, 13, 0, 46, 37, 0, 40, 22, 0]
  | 26, 8 => [
      624, 390, 0, 598, 414, 0, 597, 363, 0, 572, 413, 0, 571, 387, 0, 570, 336, 0, 546, 412, 0, 545, 386, 0, 544, 364, 0, 543, 309, 0, 520, 411,
      0, 519, 385, 0, 518, 359, 0, 517, 337, 0, 516, 282, 0, 494, 410, 0, 493, 384, 0, 492, 358, 0, 491, 338, 0, 490, 310, 0, 489, 255, 0, 468,
      409, 0, 467, 383, 0, 466, 357, 0, 465, 331, 0, 464, 311, 0, 463, 283, 0, 462, 228, 0, 441, 382, 0, 440, 356, 0, 439, 330, 0, 438, 312, 0,
      437, 284, 0, 436, 256, 0, 435, 16, 0, 408, 199, 0, 381, 174, 0, 360, 301, 0, 355, 229, 0, 354, 147, 0, 333, 274, 0, 332, 248, 0, 329, 257,
      0, 328, 202, 0, 327, 120, 0, 306, 247, 0, 305, 221, 0, 304, 286, 0, 303, 285, 0, 302, 230, 0, 300, 91, 0, 279, 234, 0, 278, 194, 0, 277,
      259, 0, 276, 258, 0, 275, 203, 0, 273, 66, 0, 252, 207, 0, 251, 167, 0, 250, 232, 0, 249, 231, 0, 246, 39, 0, 225, 180, 0, 224, 140, 0,
      223, 205, 0, 222, 204, 0, 220, 175, 0, 219, 12, 0, 208, 166, 0, 198, 153, 0, 197, 113, 0, 196, 178, 0, 195, 177, 0, 182, 148, 0, 181, 172,
      0, 171, 112, 0, 170, 86, 0, 169, 124, 0, 156, 122, 0, 155, 121, 0, 154, 145, 0, 150, 141, 0, 149, 115, 0, 144, 99, 0, 142, 97, 0, 139,
      94, 0, 130, 96, 0, 129, 95, 0, 128, 69, 0, 127, 85, 0, 123, 114, 0, 117, 72, 0, 116, 32, 0, 104, 70, 0, 103, 61, 0, 102, 60, 0,
      100, 58, 0, 90, 45, 0, 89, 5, 0, 87, 42, 0, 78, 36, 0, 77, 35, 0, 75, 41, 0, 74, 40, 0, 73, 64, 0, 67, 49, 0, 63, 4,
      0, 59, 14, 0, 52, 10, 0, 50, 8, 0, 48, 6, 0, 47, 13, 0, 46, 37, 0, 33, 15, 0]
  | 26, 12 => [
      624, 415, 0, 598, 414, 0, 597, 390, 0, 572, 413, 0, 571, 387, 0, 570, 363, 0, 545, 386, 0, 544, 364, 0, 543, 336, 0, 520, 361, 0, 518, 359,
      0, 517, 337, 0, 516, 309, 0, 494, 410, 0, 493, 334, 0, 491, 338, 0, 490, 310, 0, 489, 282, 0, 468, 409, 0, 467, 383, 0, 466, 332, 0, 464,
      311, 0, 463, 283, 0, 462, 253, 0, 442, 408, 0, 441, 382, 0, 440, 356, 0, 439, 286, 0, 437, 284, 0, 436, 256, 0, 435, 228, 0, 412, 303, 0,
      388, 354, 0, 385, 276, 0, 381, 201, 0, 360, 301, 0, 358, 259, 0, 355, 229, 0, 333, 274, 0, 331, 232, 0, 329, 257, 0, 328, 202, 0, 327, 174,
      0, 312, 278, 0, 307, 273, 0, 306, 234, 0, 304, 195, 0, 302, 203, 0, 300, 120, 0, 285, 251, 0, 279, 207, 0, 277, 178, 0, 275, 176, 0, 258,
      249, 0, 252, 168, 0, 250, 151, 0, 248, 149, 0, 246, 93, 0, 231, 114, 0, 226, 208, 0, 225, 153, 0, 224, 140, 0, 223, 124, 0, 221, 95, 0,
      219, 66, 0, 204, 170, 0, 199, 181, 0, 198, 126, 0, 196, 87, 0, 194, 68, 0, 192, 39, 0, 182, 148, 0, 177, 143, 0, 175, 141, 0, 171, 99,
      0, 169, 70, 0, 167, 41, 0, 165, 12, 0, 156, 89, 0, 154, 145, 0, 150, 116, 0, 144, 60, 0, 142, 43, 0, 129, 62, 0, 128, 94, 0, 127,
      118, 0, 123, 78, 0, 121, 103, 0, 117, 45, 0, 115, 16, 0, 113, 14, 0, 104, 37, 0, 102, 35, 0, 101, 67, 0, 100, 91, 0, 96, 51, 0,
      90, 18, 0, 77, 10, 0, 76, 42, 0, 75, 33, 0, 74, 40, 0, 73, 64, 0, 69, 24, 0, 50, 8, 0, 49, 15, 0, 48, 6, 0]
  | 27, 0 => [
      675, 458, 241, 0, 648, 457, 240, 0, 647, 432, 0, 621, 456, 239, 0, 620, 429, 212, 0, 619, 404, 0, 594, 455, 238, 0, 593, 428, 211, 0, 592, 405,
      0, 591, 376, 0, 567, 454, 237, 0, 566, 427, 210, 0, 565, 400, 183, 0, 564, 377, 0, 563, 348, 0, 540, 453, 236, 0, 539, 426, 209, 0, 538, 399,
      182, 0, 537, 378, 0, 536, 349, 0, 535, 320, 0, 513, 452, 0, 512, 425, 208, 0, 511, 398, 181, 0, 510, 371, 154, 0, 509, 350, 0, 508, 321, 0,
      507, 292, 0, 486, 451, 234, 0, 485, 424, 0, 484, 397, 180, 0, 483, 370, 153, 0, 482, 351, 0, 481, 322, 0, 480, 293, 0, 479, 264, 0, 430, 395,
      178, 0, 423, 206, 0, 402, 367, 150, 0, 401, 340, 97, 0, 396, 265, 0, 374, 339, 122, 0, 373, 312, 69, 0, 372, 297, 0, 369, 294, 0, 368, 177,
      0, 346, 311, 94, 0, 345, 284, 41, 0, 344, 269, 0, 343, 324, 0, 342, 323, 0, 341, 266, 0, 318, 283, 66, 0, 317, 256, 13, 0, 316, 229, 12,
      0, 315, 296, 0, 314, 295, 0, 313, 148, 0, 290, 255, 38, 0, 289, 228, 0, 288, 213, 0, 287, 268, 0, 286, 267, 0, 285, 126, 0, 262, 243, 0,
      261, 200, 0, 260, 185, 0, 259, 184, 0, 258, 155, 0, 257, 98, 0, 233, 172, 0, 232, 157, 0, 231, 156, 0, 230, 127, 0, 227, 152, 0, 216, 146,
      0, 215, 171, 0, 205, 144, 0, 204, 129, 0, 203, 128, 0, 202, 99, 0, 201, 70, 0, 199, 124, 0, 189, 145, 0, 188, 118, 0, 187, 143, 0, 176,
      101, 0, 175, 100, 0, 174, 71, 0, 173, 42, 0, 162, 92, 0, 161, 117, 0, 160, 125, 116, 0, 159, 115, 0, 149, 88, 0, 147, 72, 0, 135, 91,
      0, 134, 90, 0, 133, 89, 0, 132, 62, 0, 131, 96, 87, 0, 121, 60, 0, 120, 73, 0, 119, 44, 0, 108, 64, 0, 107, 63, 0, 106, 45, 36,
      0, 105, 61, 0, 104, 43, 34, 0, 103, 68, 59, 0, 93, 32, 0, 81, 37, 0, 80, 19, 10, 0, 79, 35, 0, 78, 17, 8, 0, 77, 33, 0,
      76, 15, 6, 0, 75, 40, 31, 0, 65, 4, 0, 53, 9, 0, 51, 16, 7, 0, 49, 14, 5, 0, 47, 3, 0]
  | 28, 2 => [
      728, 503, 0, 700, 502, 0, 699, 476, 0, 672, 501, 0, 671, 473, 0, 670, 447, 0, 644, 500, 0, 643, 472, 0, 642, 448, 0, 641, 418, 0, 616, 499,
      0, 615, 471, 0, 614, 443, 0, 613, 419, 0, 612, 389, 0, 588, 498, 0, 587, 470, 0, 586, 442, 0, 585, 420, 0, 584, 390, 0, 583, 360, 0, 560,
      497, 0, 559, 469, 0, 558, 441, 0, 557, 413, 0, 556, 391, 0, 555, 361, 0, 554, 331, 0, 532, 496, 0, 531, 468, 0, 530, 440, 0, 529, 412, 0,
      528, 392, 0, 527, 362, 0, 526, 332, 0, 525, 302, 0, 474, 438, 0, 467, 273, 0, 445, 409, 0, 444, 381, 0, 439, 303, 0, 416, 380, 0, 415, 352,
      0, 414, 336, 0, 411, 333, 0, 410, 274, 0, 387, 351, 0, 386, 323, 0, 385, 307, 0, 384, 364, 0, 383, 363, 0, 382, 304, 0, 358, 322, 0, 357,
      294, 0, 356, 278, 0, 355, 335, 0, 354, 334, 0, 353, 275, 0, 329, 293, 0, 328, 265, 0, 327, 249, 0, 326, 306, 0, 325, 305, 0, 324, 246, 0,
      300, 264, 0, 299, 236, 0, 298, 220, 0, 297, 277, 0, 296, 276, 0, 295, 217, 0, 271, 235, 0, 270, 207, 0, 269, 191, 0, 268, 248, 0, 267, 247,
      0, 266, 188, 0, 252, 216, 0, 245, 209, 0, 244, 224, 0, 242, 206, 0, 241, 178, 0, 240, 162, 0, 239, 219, 0, 238, 218, 0, 237, 159, 0, 223,
      187, 0, 215, 195, 0, 213, 177, 0, 212, 149, 0, 211, 133, 0, 210, 190, 0, 208, 130, 0, 196, 160, 0, 194, 158, 0, 189, 180, 0, 186, 166, 0,
      184, 148, 0, 183, 120, 0, 182, 104, 0, 181, 161, 0, 179, 101, 0, 168, 132, 0, 167, 131, 0, 165, 129, 0, 157, 137, 0, 155, 119, 0, 154, 91,
      0, 153, 75, 0, 152, 103, 0, 151, 102, 0, 150, 72, 0, 140, 94, 0, 139, 93, 0, 138, 92, 0, 136, 100, 0, 128, 108, 0, 126, 90, 0, 125,
      62, 0, 124, 46, 0, 123, 74, 0, 122, 73, 0, 121, 43, 0, 112, 66, 0, 111, 65, 0, 110, 64, 0, 109, 63, 0, 107, 71, 0, 99, 79, 0,
      97, 61, 0, 96, 47, 0, 95, 17, 0, 84, 38, 0, 83, 37, 0, 82, 36, 0, 81, 45, 0, 80, 44, 0, 78, 42, 0, 70, 50, 0, 68, 32,
      0, 67, 18, 0, 56, 20, 0, 55, 9, 0, 54, 8, 0, 53, 7, 0, 52, 16, 0, 51, 15, 0, 41, 21, 0, 34, 14, 0, 33, 13, 0]
  | 28, 4 => [
      728, 503, 0, 700, 502, 0, 699, 476, 0, 672, 501, 0, 671, 473, 0, 670, 447, 0, 644, 500, 0, 643, 472, 0, 642, 448, 0, 641, 418, 0, 616, 499,
      0, 615, 471, 0, 614, 443, 0, 613, 419, 0, 612, 389, 0, 588, 498, 0, 587, 470, 0, 586, 442, 0, 585, 420, 0, 584, 390, 0, 583, 360, 0, 560,
      497, 0, 559, 469, 0, 558, 441, 0, 557, 413, 0, 556, 391, 0, 555, 361, 0, 554, 331, 0, 532, 496, 0, 531, 468, 0, 530, 440, 0, 529, 412, 0,
      528, 392, 0, 527, 362, 0, 526, 332, 0, 525, 302, 0, 474, 438, 0, 467, 273, 0, 445, 409, 0, 444, 381, 0, 439, 303, 0, 416, 380, 0, 415, 352,
      0, 414, 336, 0, 411, 333, 0, 410, 274, 0, 387, 351, 0, 386, 323, 0, 385, 307, 0, 384, 267, 0, 383, 363, 0, 382, 304, 0, 358, 322, 0, 357,
      308, 0, 356, 278, 0, 355, 238, 0, 354, 334, 0, 353, 275, 0, 329, 293, 0, 328, 279, 0, 327, 249, 0, 326, 209, 0, 325, 305, 0, 324, 246, 0,
      300, 264, 0, 299, 250, 0, 298, 220, 0, 297, 180, 0, 296, 276, 0, 295, 217, 0, 294, 245, 0, 271, 235, 0, 270, 221, 0, 269, 191, 0, 268, 151,
      0, 266, 188, 0, 265, 216, 0, 252, 206, 0, 247, 211, 0, 244, 224, 0, 242, 179, 0, 241, 192, 0, 240, 162, 0, 239, 122, 0, 237, 159, 0, 236,
      187, 0, 223, 177, 0, 218, 182, 0, 215, 195, 0, 213, 150, 0, 212, 163, 0, 210, 103, 0, 208, 130, 0, 207, 158, 0, 196, 160, 0, 194, 148, 0,
      189, 153, 0, 186, 166, 0, 184, 121, 0, 183, 134, 0, 181, 74, 0, 178, 129, 0, 168, 24, 0, 167, 131, 0, 165, 119, 0, 157, 137, 0, 155, 92,
      0, 154, 91, 0, 152, 45, 0, 149, 100, 0, 140, 104, 0, 139, 93, 0, 138, 102, 0, 136, 90, 0, 133, 124, 0, 128, 108, 0, 126, 63, 0, 125,
      76, 0, 123, 16, 0, 120, 71, 0, 112, 66, 0, 111, 75, 0, 110, 101, 0, 109, 73, 0, 107, 61, 0, 99, 79, 0, 97, 34, 0, 96, 47, 0,
      84, 38, 0, 83, 37, 0, 82, 46, 0, 81, 72, 0, 80, 44, 0, 70, 50, 0, 67, 18, 0, 64, 15, 0, 62, 42, 0, 56, 20, 0, 55, 9,
      0, 54, 8, 0, 53, 17, 0, 52, 43, 0, 49, 13, 0, 39, 3, 0, 32, 12, 0]
  | 28, 6 => [
      728, 503, 0, 700, 502, 0, 699, 476, 0, 672, 501, 0, 671, 473, 0, 670, 447, 0, 644, 500, 0, 643, 472, 0, 642, 448, 0, 641, 418, 0, 616, 499,
      0, 615, 471, 0, 614, 443, 0, 613, 419, 0, 612, 389, 0, 588, 498, 0, 587, 470, 0, 586, 442, 0, 585, 414, 0, 584, 390, 0, 583, 360, 0, 560,
      497, 0, 559, 469, 0, 558, 441, 0, 557, 413, 0, 556, 385, 0, 555, 361, 0, 554, 331, 0, 532, 496, 0, 531, 468, 0, 530, 440, 0, 529, 412, 0,
      528, 392, 0, 527, 356, 0, 526, 332, 0, 525, 302, 0, 474, 438, 0, 467, 273, 0, 445, 409, 0, 444, 381, 0, 439, 303, 0, 416, 380, 0, 415, 352,
      0, 411, 240, 0, 410, 274, 0, 387, 351, 0, 386, 323, 0, 384, 364, 0, 383, 363, 0, 382, 211, 0, 358, 322, 0, 357, 308, 0, 355, 335, 0, 354,
      334, 0, 353, 182, 0, 336, 327, 0, 329, 293, 0, 328, 279, 0, 326, 306, 0, 325, 305, 0, 324, 159, 0, 307, 298, 0, 300, 264, 0, 299, 250, 0,
      297, 277, 0, 296, 276, 0, 295, 130, 0, 294, 245, 0, 278, 269, 0, 271, 235, 0, 270, 221, 0, 268, 248, 0, 267, 247, 0, 266, 101, 0, 265, 216,
      0, 252, 206, 0, 249, 213, 0, 244, 224, 0, 242, 179, 0, 241, 192, 0, 239, 219, 0, 238, 218, 0, 237, 72, 0, 236, 187, 0, 223, 177, 0, 220,
      184, 0, 215, 195, 0, 212, 163, 0, 210, 190, 0, 209, 189, 0, 208, 37, 0, 207, 158, 0, 196, 160, 0, 194, 148, 0, 191, 155, 0, 186, 166, 0,
      183, 120, 0, 181, 132, 0, 180, 131, 0, 178, 129, 0, 168, 122, 0, 167, 121, 0, 165, 119, 0, 162, 153, 0, 157, 137, 0, 154, 105, 0, 152, 103,
      0, 150, 14, 0, 149, 100, 0, 140, 104, 0, 139, 93, 0, 138, 102, 0, 136, 90, 0, 133, 84, 0, 128, 108, 0, 126, 63, 0, 125, 76, 0, 123,
      74, 0, 112, 66, 0, 111, 75, 0, 110, 64, 0, 109, 73, 0, 99, 79, 0, 96, 47, 0, 95, 46, 0, 94, 45, 0, 91, 71, 0, 83, 20, 0,
      82, 36, 0, 81, 35, 0, 78, 42, 0, 68, 32, 0, 67, 18, 0, 62, 13, 0, 61, 41, 0, 56, 10, 0, 55, 9, 0, 54, 8, 0, 52, 6,
      0, 51, 15, 0, 50, 4, 0, 49, 3, 0, 44, 24, 0, 26, 17, 0, 21, 12, 0]
  | 28, 8 => [
      728, 503, 0, 700, 502, 0, 699, 474, 0, 672, 501, 0, 671, 473, 0, 670, 445, 0, 644, 500, 0, 643, 472, 0, 642, 448, 0, 641, 416, 0, 616, 499,
      0, 615, 471, 0, 614, 443, 0, 613, 419, 0, 612, 387, 0, 588, 498, 0, 587, 470, 0, 586, 442, 0, 585, 420, 0, 584, 390, 0, 583, 358, 0, 560,
      497, 0, 559, 469, 0, 558, 441, 0, 557, 413, 0, 556, 391, 0, 555, 361, 0, 554, 329, 0, 532, 496, 0, 531, 468, 0, 530, 440, 0, 529, 412, 0,
      528, 392, 0, 527, 362, 0, 526, 332, 0, 525, 300, 0, 467, 242, 0, 444, 381, 0, 439, 303, 0, 438, 215, 0, 415, 352, 0, 414, 336, 0, 411, 333,
      0, 410, 274, 0, 409, 186, 0, 386, 323, 0, 385, 307, 0, 384, 364, 0, 383, 363, 0, 382, 304, 0, 380, 157, 0, 357, 308, 0, 356, 278, 0, 355,
      335, 0, 354, 334, 0, 353, 275, 0, 351, 128, 0, 328, 279, 0, 327, 249, 0, 326, 306, 0, 325, 305, 0, 324, 246, 0, 322, 97, 0, 299, 250, 0,
      298, 220, 0, 297, 277, 0, 296, 276, 0, 295, 188, 0, 294, 245, 0, 293, 70, 0, 271, 235, 0, 270, 221, 0, 269, 191, 0, 268, 248, 0, 267, 247,
      0, 266, 159, 0, 265, 216, 0, 264, 41, 0, 252, 206, 0, 241, 192, 0, 240, 162, 0, 239, 219, 0, 238, 218, 0, 237, 130, 0, 236, 187, 0, 224,
      178, 0, 223, 177, 0, 213, 150, 0, 212, 149, 0, 211, 133, 0, 210, 161, 0, 209, 189, 0, 208, 101, 0, 196, 160, 0, 195, 132, 0, 194, 158, 0,
      184, 148, 0, 183, 134, 0, 182, 104, 0, 181, 103, 0, 179, 43, 0, 168, 122, 0, 167, 131, 0, 166, 120, 0, 165, 129, 0, 155, 119, 0, 154, 105,
      0, 152, 74, 0, 151, 102, 0, 140, 94, 0, 139, 93, 0, 138, 92, 0, 137, 91, 0, 125, 76, 0, 124, 75, 0, 123, 16, 0, 121, 14, 0, 112,
      66, 0, 111, 65, 0, 110, 64, 0, 108, 62, 0, 107, 71, 0, 100, 80, 0, 96, 47, 0, 95, 46, 0, 90, 12, 0, 84, 38, 0, 83, 37, 0,
      81, 35, 0, 79, 33, 0, 78, 42, 0, 73, 53, 0, 68, 32, 0, 67, 4, 0, 56, 20, 0, 54, 8, 0, 52, 6, 0, 51, 15, 0, 49, 13,
      0, 44, 24, 0, 39, 3, 0, 26, 17, 0]
  | 28, 12 => [
      728, 503, 0, 700, 502, 0, 699, 476, 0, 672, 474, 0, 671, 473, 0, 670, 447, 0, 644, 500, 0, 643, 445, 0, 642, 448, 0, 641, 418, 0, 616, 499,
      0, 615, 471, 0, 614, 420, 0, 613, 419, 0, 612, 389, 0, 587, 470, 0, 586, 442, 0, 585, 391, 0, 584, 390, 0, 583, 360, 0, 560, 497, 0, 558,
      441, 0, 557, 413, 0, 556, 362, 0, 555, 361, 0, 554, 331, 0, 532, 496, 0, 531, 468, 0, 529, 412, 0, 528, 392, 0, 527, 333, 0, 526, 332, 0,
      525, 300, 0, 498, 327, 0, 469, 304, 0, 467, 273, 0, 444, 381, 0, 440, 269, 0, 439, 303, 0, 438, 244, 0, 416, 380, 0, 415, 352, 0, 411, 246,
      0, 410, 274, 0, 409, 215, 0, 387, 351, 0, 386, 323, 0, 384, 364, 0, 383, 363, 0, 382, 217, 0, 358, 322, 0, 357, 308, 0, 355, 335, 0, 354,
      334, 0, 353, 188, 0, 336, 219, 0, 328, 279, 0, 326, 306, 0, 325, 305, 0, 324, 159, 0, 307, 298, 0, 299, 250, 0, 297, 277, 0, 296, 276, 0,
      295, 124, 0, 294, 245, 0, 293, 186, 0, 278, 242, 0, 271, 235, 0, 270, 192, 0, 268, 190, 0, 267, 247, 0, 266, 101, 0, 264, 128, 0, 252, 216,
      0, 249, 240, 0, 241, 163, 0, 239, 161, 0, 237, 72, 0, 224, 151, 0, 223, 187, 0, 220, 93, 0, 218, 209, 0, 213, 177, 0, 212, 134, 0, 210,
      132, 0, 208, 43, 0, 206, 99, 0, 196, 160, 0, 195, 122, 0, 191, 182, 0, 189, 180, 0, 183, 105, 0, 181, 74, 0, 179, 14, 0, 168, 95, 0,
      166, 66, 0, 165, 129, 0, 162, 153, 0, 158, 138, 0, 155, 119, 0, 154, 64, 0, 152, 45, 0, 148, 70, 0, 139, 39, 0, 137, 47, 0, 136, 100,
      0, 133, 97, 0, 131, 111, 0, 126, 90, 0, 125, 35, 0, 123, 16, 0, 112, 12, 0, 110, 37, 0, 109, 73, 0, 108, 18, 0, 107, 71, 0, 104,
      84, 0, 102, 82, 0, 96, 6, 0, 83, 20, 0, 81, 8, 0, 80, 44, 0, 78, 42, 0, 75, 55, 0, 68, 32, 0, 61, 41, 0, 56, 10, 0,
      53, 17, 0, 51, 15, 0, 46, 26, 0]
  | 28, 14 => [
      728, 503, 0, 700, 502, 0, 699, 476, 0, 672, 501, 0, 671, 473, 0, 670, 447, 0, 643, 472, 0, 642, 448, 0, 641, 418, 0, 616, 445, 0, 614, 443,
      0, 613, 419, 0, 612, 389, 0, 588, 498, 0, 587, 416, 0, 585, 420, 0, 584, 390, 0, 583, 360, 0, 560, 497, 0, 559, 469, 0, 558, 414, 0, 556,
      391, 0, 555, 361, 0, 554, 329, 0, 532, 496, 0, 531, 468, 0, 530, 440, 0, 529, 364, 0, 527, 362, 0, 526, 332, 0, 525, 302, 0, 500, 383, 0,
      474, 438, 0, 471, 354, 0, 467, 273, 0, 444, 381, 0, 442, 335, 0, 439, 303, 0, 415, 352, 0, 413, 306, 0, 411, 333, 0, 410, 274, 0, 409, 244,
      0, 392, 356, 0, 387, 351, 0, 386, 323, 0, 384, 248, 0, 382, 275, 0, 380, 215, 0, 363, 327, 0, 357, 308, 0, 355, 219, 0, 353, 246, 0, 336,
      300, 0, 334, 325, 0, 328, 279, 0, 326, 190, 0, 324, 217, 0, 322, 157, 0, 307, 298, 0, 305, 296, 0, 299, 236, 0, 297, 161, 0, 295, 188, 0,
      294, 245, 0, 293, 128, 0, 278, 269, 0, 276, 140, 0, 271, 235, 0, 270, 221, 0, 268, 124, 0, 266, 130, 0, 265, 216, 0, 264, 99, 0, 252, 206,
      0, 249, 149, 0, 247, 211, 0, 242, 179, 0, 241, 192, 0, 239, 103, 0, 237, 101, 0, 224, 178, 0, 220, 184, 0, 218, 182, 0, 212, 163, 0, 210,
      74, 0, 208, 72, 0, 207, 187, 0, 195, 95, 0, 194, 158, 0, 191, 155, 0, 189, 153, 0, 183, 134, 0, 181, 45, 0, 177, 70, 0, 168, 68, 0,
      167, 131, 0, 166, 120, 0, 165, 129, 0, 162, 126, 0, 160, 111, 0, 154, 91, 0, 152, 16, 0, 150, 43, 0, 148, 41, 0, 139, 76, 0, 138, 102,
      0, 137, 47, 0, 136, 100, 0, 133, 97, 0, 125, 62, 0, 121, 14, 0, 119, 12, 0, 112, 66, 0, 110, 37, 0, 109, 73, 0, 108, 18, 0, 107,
      71, 0, 104, 84, 0, 96, 33, 0, 83, 20, 0, 82, 46, 0, 81, 8, 0, 80, 44, 0, 75, 55, 0, 67, 4, 0, 56, 10, 0, 53, 17, 0,
      49, 13, 0, 42, 22, 0, 39, 3, 0]
  | 29, 0 => [
      112, 345, 0, 215, 38, 0, 278, 107, 0, 432, 663, 0, 54, 285, 0, 145, 286, 0, 125, 173, 0, 67, 405, 0, 454, 249, 0, 318, 429, 0, 43, 248,
      0, 396, 247, 0, 82, 606, 0, 66, 346, 0, 334, 103, 0, 159, 347, 0, 228, 754, 0, 335, 428, 0, 114, 49, 0, 75, 487, 0, 53, 258, 0, 45,
      246, 0, 70, 402, 0, 460, 367, 0, 333, 370, 0, 3, 40, 0, 105, 306, 0, 633, 372, 0, 25, 196, 0, 33, 199, 0, 96, 15, 0, 430, 579, 0,
      634, 108, 0, 338, 317, 0, 425, 224, 0, 188, 77, 0, 576, 46, 0, 98, 17, 0, 22, 143, 0, 14, 342, 0, 279, 214, 0, 484, 373, 0, 305, 128,
      0, 84, 225, 0, 604, 52, 0, 34, 99, 0, 319, 63, 0, 16, 316, 0, 136, 127, 0, 457, 522, 0, 13, 519, 0, 231, 155, 0, 575, 79, 0, 664,
      48, 0, 607, 195, 0, 220, 183, 0, 694, 142, 0, 303, 340, 0, 364, 313, 0, 7, 139, 0, 515, 404, 0, 544, 493, 0, 363, 400, 0, 4, 198, 0,
      95, 227, 0, 549, 456, 0, 158, 9, 0, 490, 667, 0, 605, 47, 0, 309, 244, 0, 116, 197, 0, 217, 106, 0, 547, 426, 0, 65, 169, 0, 485, 464,
      0, 546, 397, 0, 276, 165, 0, 261, 56, 0, 126, 219, 0, 637, 135, 0, 423, 252, 0, 724, 18, 0, 753, 520, 0, 399, 194, 0, 395, 164, 0, 725,
      201, 0, 157, 289, 0, 24, 255, 0, 12, 93, 0, 545, 368, 0, 245, 74, 0, 453, 462, 0, 57, 288, 0, 37, 102, 0, 274, 163, 0, 577, 376, 0,
      666, 433, 0, 573, 21, 0, 543, 310, 0, 58, 229, 0, 153, 259, 0, 129, 403, 0, 280, 109, 0, 87, 39, 0, 518, 44, 0, 424, 343, 0, 337, 160,
      0, 394, 133, 0, 94, 73, 0, 696, 144, 0, 35, 100, 0, 5, 81, 0, 483, 312, 0, 68, 172, 0, 516, 283, 0, 192, 550, 0, 115, 166, 0, 162,
      69, 0, 308, 287, 0, 635, 434, 0, 55, 232, 0, 665, 113, 0, 693, 141, 0, 336, 315, 0, 427, 222, 0, 123, 132, 0, 218, 97, 0, 365, 344, 0,
      638, 517, 0, 603, 51, 0, 185, 8, 0, 138, 578, 0, 273, 72, 0, 277, 314, 0, 243, 42, 0, 202, 435, 0, 216, 253, 0, 23, 134, 0, 513, 282,
      0, 28, 580, 0, 636, 76, 0, 275, 104, 0, 723, 19, 0, 455, 374, 0, 304, 223, 0, 514, 463, 0, 86, 167, 0, 369, 348, 0, 156, 406, 0, 307,
      186, 0, 190, 339, 0, 27, 78, 0, 398, 137, 0, 366, 189, 0, 83, 254, 0, 174, 375, 0, 36, 226, 0, 488, 609, 0, 203, 26, 0, 213, 250, 0,
      85, 256, 0, 608, 459, 0, 695, 171, 0, 548, 377, 0, 458, 257, 0, 130, 492, 0, 64, 168, 0, 187, 10, 0, 184, 193, 0, 489, 284, 0]
  | 30, 2 => [
      840, 599, 0, 810, 598, 0, 809, 570, 0, 780, 597, 0, 779, 567, 0, 778, 539, 0, 750, 596, 0, 749, 566, 0, 748, 540, 0, 747, 508, 0, 720, 595,
      0, 719, 565, 0, 718, 535, 0, 717, 509, 0, 716, 477, 0, 690, 594, 0, 689, 564, 0, 688, 534, 0, 687, 510, 0, 686, 478, 0, 685, 446, 0, 660,
      593, 0, 659, 563, 0, 658, 533, 0, 657, 503, 0, 656, 479, 0, 655, 447, 0, 654, 415, 0, 630, 592, 0, 629, 562, 0, 628, 532, 0, 627, 502, 0,
      626, 480, 0, 625, 448, 0, 624, 416, 0, 623, 384, 0, 568, 530, 0, 561, 353, 0, 537, 499, 0, 536, 469, 0, 531, 385, 0, 506, 468, 0, 505, 438,
      0, 504, 420, 0, 501, 417, 0, 500, 354, 0, 475, 437, 0, 474, 407, 0, 473, 389, 0, 472, 450, 0, 471, 449, 0, 470, 386, 0, 444, 406, 0, 443,
      390, 0, 442, 358, 0, 441, 419, 0, 440, 418, 0, 439, 355, 0, 413, 375, 0, 412, 359, 0, 411, 327, 0, 410, 388, 0, 409, 387, 0, 408, 324, 0,
      382, 360, 0, 381, 328, 0, 380, 296, 0, 379, 357, 0, 378, 356, 0, 377, 293, 0, 376, 323, 0, 351, 329, 0, 350, 297, 0, 349, 265, 0, 348, 326,
      0, 347, 325, 0, 346, 262, 0, 345, 292, 0, 344, 322, 0, 320, 298, 0, 319, 266, 0, 318, 234, 0, 317, 295, 0, 316, 294, 0, 315, 231, 0, 314,
      261, 0, 313, 291, 0, 289, 267, 0, 288, 235, 0, 287, 203, 0, 286, 264, 0, 285, 263, 0, 284, 200, 0, 283, 230, 0, 282, 260, 0, 270, 232, 0,
      258, 236, 0, 257, 204, 0, 256, 172, 0, 255, 233, 0, 254, 201, 0, 253, 169, 0, 252, 199, 0, 251, 229, 0, 240, 202, 0, 239, 189, 0, 227, 205,
      0, 226, 173, 0, 225, 141, 0, 224, 171, 0, 223, 170, 0, 222, 138, 0, 221, 168, 0, 220, 198, 0, 210, 160, 0, 209, 159, 0, 208, 158, 0, 196,
      174, 0, 195, 142, 0, 194, 110, 0, 193, 140, 0, 192, 139, 0, 191, 107, 0, 190, 137, 0, 180, 130, 0, 179, 129, 0, 178, 128, 0, 177, 127, 0,
      167, 100, 0, 165, 143, 0, 164, 111, 0, 163, 79, 0, 162, 109, 0, 161, 108, 0, 150, 112, 0, 149, 99, 0, 148, 98, 0, 147, 97, 0, 146, 96,
      0, 136, 69, 0, 134, 81, 0, 133, 80, 0, 132, 48, 0, 131, 78, 0, 120, 70, 0, 119, 40, 0, 118, 68, 0, 117, 67, 0, 116, 66, 0, 115,
      106, 0, 105, 38, 0, 103, 65, 0, 102, 49, 0, 101, 17, 0, 90, 23, 0, 89, 51, 0, 88, 50, 0, 87, 37, 0, 86, 77, 0, 85, 76, 0,
      84, 75, 0, 74, 36, 0, 72, 34, 0, 71, 18, 0, 60, 22, 0, 59, 9, 0, 58, 20, 0, 57, 19, 0, 56, 47, 0, 55, 46, 0, 54, 45,
      0, 44, 35, 0, 43, 5, 0, 25, 16, 0, 24, 15, 0, 13, 4, 0]
  | 30, 4 => [
      840, 599, 0, 810, 598, 0, 809, 570, 0, 780, 597, 0, 779, 567, 0, 778, 539, 0, 750, 596, 0, 749, 566, 0, 748, 540, 0, 747, 508, 0, 720, 595,
      0, 719, 565, 0, 718, 535, 0, 717, 509, 0, 716, 477, 0, 690, 594, 0, 689, 564, 0, 688, 534, 0, 687, 510, 0, 686, 478, 0, 685, 446, 0, 660,
      593, 0, 659, 563, 0, 658, 533, 0, 657, 503, 0, 656, 479, 0, 655, 447, 0, 654, 415, 0, 630, 592, 0, 629, 562, 0, 628, 532, 0, 627, 502, 0,
      626, 480, 0, 625, 448, 0, 624, 416, 0, 623, 384, 0, 568, 530, 0, 561, 353, 0, 537, 499, 0, 536, 469, 0, 531, 385, 0, 506, 468, 0, 505, 438,
      0, 504, 420, 0, 501, 417, 0, 500, 354, 0, 475, 437, 0, 474, 407, 0, 473, 389, 0, 472, 450, 0, 471, 449, 0, 470, 386, 0, 444, 406, 0, 443,
      376, 0, 442, 358, 0, 441, 419, 0, 440, 418, 0, 439, 355, 0, 413, 375, 0, 412, 345, 0, 411, 327, 0, 410, 388, 0, 409, 387, 0, 408, 324, 0,
      382, 360, 0, 381, 314, 0, 380, 296, 0, 379, 357, 0, 378, 356, 0, 377, 293, 0, 351, 329, 0, 350, 283, 0, 349, 265, 0, 348, 326, 0, 347, 325,
      0, 346, 262, 0, 344, 322, 0, 330, 292, 0, 323, 285, 0, 320, 298, 0, 319, 252, 0, 318, 234, 0, 317, 295, 0, 316, 294, 0, 315, 231, 0, 313,
      291, 0, 299, 261, 0, 289, 267, 0, 288, 221, 0, 287, 203, 0, 286, 264, 0, 284, 200, 0, 282, 260, 0, 270, 232, 0, 268, 230, 0, 263, 254, 0,
      258, 236, 0, 257, 190, 0, 256, 172, 0, 255, 233, 0, 253, 169, 0, 251, 229, 0, 240, 202, 0, 239, 201, 0, 237, 199, 0, 227, 205, 0, 226, 159,
      0, 225, 141, 0, 224, 171, 0, 223, 170, 0, 222, 138, 0, 220, 198, 0, 210, 160, 0, 209, 130, 0, 208, 158, 0, 206, 168, 0, 196, 174, 0, 195,
      128, 0, 194, 110, 0, 193, 140, 0, 192, 139, 0, 191, 107, 0, 189, 167, 0, 180, 26, 0, 179, 129, 0, 178, 111, 0, 177, 127, 0, 175, 137, 0,
      165, 143, 0, 164, 97, 0, 163, 79, 0, 162, 109, 0, 161, 108, 0, 150, 112, 0, 149, 99, 0, 148, 98, 0, 147, 80, 0, 146, 96, 0, 144, 106,
      0, 136, 69, 0, 134, 81, 0, 133, 66, 0, 132, 48, 0, 131, 78, 0, 120, 82, 0, 119, 40, 0, 118, 68, 0, 117, 67, 0, 116, 49, 0, 115,
      77, 0, 105, 38, 0, 103, 65, 0, 102, 35, 0, 100, 47, 0, 90, 23, 0, 89, 51, 0, 88, 50, 0, 87, 37, 0, 86, 36, 0, 85, 76, 0,
      75, 53, 0, 74, 7, 0, 71, 18, 0, 70, 17, 0, 60, 22, 0, 59, 9, 0, 58, 20, 0, 57, 19, 0, 56, 6, 0, 54, 45, 0, 46, 24,
      0, 41, 3, 0, 34, 12, 0, 25, 16, 0, 13, 4, 0]
  | 30, 6 => [
      840, 599, 0, 810, 598, 0, 809, 570, 0, 780, 597, 0, 779, 567, 0, 778, 539, 0, 750, 596, 0, 749, 566, 0, 748, 540, 0, 747, 508, 0, 720, 595,
      0, 719, 565, 0, 718, 535, 0, 717, 509, 0, 716, 477, 0, 690, 594, 0, 689, 564, 0, 688, 534, 0, 687, 510, 0, 686, 478, 0, 685, 446, 0, 660,
      593, 0, 659, 563, 0, 658, 533, 0, 657, 503, 0, 656, 479, 0, 655, 447, 0, 654, 415, 0, 630, 592, 0, 629, 562, 0, 628, 532, 0, 627, 502, 0,
      626, 480, 0, 625, 448, 0, 624, 416, 0, 623, 384, 0, 568, 530, 0, 561, 353, 0, 537, 499, 0, 536, 469, 0, 531, 385, 0, 506, 468, 0, 505, 438,
      0, 504, 420, 0, 501, 417, 0, 500, 354, 0, 475, 437, 0, 474, 407, 0, 473, 389, 0, 472, 347, 0, 471, 449, 0, 470, 386, 0, 444, 406, 0, 443,
      390, 0, 442, 358, 0, 441, 316, 0, 440, 418, 0, 439, 355, 0, 413, 375, 0, 412, 359, 0, 411, 327, 0, 410, 285, 0, 409, 387, 0, 408, 324, 0,
      382, 360, 0, 381, 328, 0, 380, 296, 0, 379, 254, 0, 378, 356, 0, 377, 293, 0, 376, 323, 0, 351, 329, 0, 350, 297, 0, 349, 265, 0, 348, 223,
      0, 346, 262, 0, 345, 292, 0, 344, 322, 0, 330, 263, 0, 325, 287, 0, 320, 298, 0, 319, 266, 0, 318, 234, 0, 317, 192, 0, 315, 231, 0, 314,
      261, 0, 313, 291, 0, 299, 232, 0, 294, 256, 0, 289, 267, 0, 288, 235, 0, 286, 171, 0, 284, 200, 0, 283, 230, 0, 282, 260, 0, 270, 220, 0,
      268, 201, 0, 258, 236, 0, 257, 204, 0, 255, 140, 0, 253, 169, 0, 252, 199, 0, 251, 229, 0, 240, 190, 0, 239, 189, 0, 237, 170, 0, 227, 205,
      0, 226, 159, 0, 225, 203, 0, 224, 109, 0, 222, 138, 0, 221, 168, 0, 210, 172, 0, 209, 142, 0, 208, 158, 0, 206, 139, 0, 198, 160, 0, 196,
      174, 0, 195, 128, 0, 194, 141, 0, 193, 78, 0, 191, 107, 0, 180, 130, 0, 179, 129, 0, 178, 111, 0, 177, 127, 0, 175, 137, 0, 167, 100, 0,
      165, 143, 0, 164, 97, 0, 163, 110, 0, 162, 47, 0, 150, 112, 0, 149, 99, 0, 148, 98, 0, 147, 80, 0, 146, 108, 0, 136, 69, 0, 134, 96,
      0, 133, 66, 0, 131, 6, 0, 120, 82, 0, 119, 81, 0, 118, 68, 0, 117, 79, 0, 116, 49, 0, 113, 75, 0, 106, 84, 0, 105, 67, 0, 102,
      35, 0, 101, 48, 0, 90, 40, 0, 89, 51, 0, 88, 50, 0, 87, 37, 0, 85, 76, 0, 77, 55, 0, 72, 34, 0, 71, 18, 0, 70, 17, 0,
      65, 43, 0, 60, 22, 0, 59, 9, 0, 58, 20, 0, 54, 4, 0, 53, 44, 0, 46, 24, 0, 41, 19, 0, 36, 14, 0, 12, 3, 0]
  | 30, 8 => [
      840, 599, 0, 810, 598, 0, 809, 570, 0, 780, 597, 0, 779, 567, 0, 778, 539, 0, 750, 596, 0, 749, 566, 0, 748, 540, 0, 747, 508, 0, 720, 595,
      0, 719, 565, 0, 718, 535, 0, 717, 509, 0, 716, 477, 0, 690, 594, 0, 689, 564, 0, 688, 534, 0, 687, 504, 0, 686, 478, 0, 685, 446, 0, 660,
      593, 0, 659, 563, 0, 658, 533, 0, 657, 503, 0, 656, 473, 0, 655, 447, 0, 654, 415, 0, 630, 592, 0, 629, 562, 0, 628, 532, 0, 627, 502, 0,
      626, 480, 0, 625, 442, 0, 624, 416, 0, 623, 384, 0, 568, 530, 0, 561, 353, 0, 537, 499, 0, 536, 469, 0, 531, 385, 0, 506, 468, 0, 505, 438,
      0, 501, 318, 0, 500, 354, 0, 475, 437, 0, 474, 407, 0, 472, 450, 0, 471, 449, 0, 470, 287, 0, 444, 406, 0, 443, 390, 0, 441, 419, 0, 440,
      418, 0, 439, 256, 0, 420, 411, 0, 413, 375, 0, 412, 359, 0, 410, 388, 0, 409, 387, 0, 408, 231, 0, 389, 380, 0, 382, 360, 0, 381, 328, 0,
      379, 357, 0, 378, 356, 0, 377, 200, 0, 376, 323, 0, 358, 349, 0, 351, 329, 0, 350, 297, 0, 348, 326, 0, 347, 325, 0, 346, 169, 0, 345, 292,
      0, 344, 322, 0, 330, 263, 0, 327, 289, 0, 320, 298, 0, 319, 266, 0, 317, 295, 0, 316, 294, 0, 315, 138, 0, 314, 261, 0, 313, 291, 0, 299,
      232, 0, 296, 258, 0, 288, 235, 0, 286, 264, 0, 285, 201, 0, 284, 107, 0, 283, 230, 0, 282, 260, 0, 270, 220, 0, 268, 189, 0, 267, 229, 0,
      265, 227, 0, 257, 190, 0, 255, 202, 0, 254, 170, 0, 253, 70, 0, 252, 199, 0, 251, 198, 0, 240, 173, 0, 239, 172, 0, 237, 158, 0, 236, 140,
      0, 234, 225, 0, 226, 159, 0, 224, 171, 0, 223, 139, 0, 222, 45, 0, 210, 160, 0, 209, 142, 0, 208, 141, 0, 206, 168, 0, 205, 196, 0, 203,
      194, 0, 195, 128, 0, 193, 109, 0, 191, 14, 0, 180, 130, 0, 179, 129, 0, 178, 111, 0, 177, 127, 0, 174, 165, 0, 167, 100, 0, 164, 97, 0,
      162, 78, 0, 161, 108, 0, 150, 112, 0, 149, 99, 0, 148, 110, 0, 147, 80, 0, 144, 106, 0, 143, 90, 0, 137, 115, 0, 136, 98, 0, 133, 66,
      0, 132, 79, 0, 131, 16, 0, 120, 82, 0, 119, 81, 0, 118, 68, 0, 116, 49, 0, 113, 75, 0, 103, 65, 0, 102, 35, 0, 101, 48, 0, 96,
      74, 0, 89, 51, 0, 87, 37, 0, 86, 77, 0, 85, 6, 0, 84, 46, 0, 72, 50, 0, 71, 4, 0, 60, 22, 0, 58, 20, 0, 57, 19, 0,
      55, 17, 0, 53, 44, 0, 43, 34, 0, 41, 3, 0, 24, 15, 0]
  | 30, 12 => [
      840, 570, 0, 810, 598, 0, 809, 539, 0, 780, 597, 0, 779, 567, 0, 778, 508, 0, 750, 596, 0, 749, 566, 0, 748, 540, 0, 747, 477, 0, 720, 595,
      0, 719, 565, 0, 718, 535, 0, 717, 509, 0, 716, 446, 0, 690, 594, 0, 689, 564, 0, 688, 534, 0, 687, 510, 0, 686, 478, 0, 685, 415, 0, 660,
      593, 0, 659, 563, 0, 658, 533, 0, 657, 503, 0, 656, 479, 0, 655, 447, 0, 654, 384, 0, 629, 562, 0, 628, 532, 0, 627, 502, 0, 626, 480, 0,
      625, 448, 0, 624, 416, 0, 623, 20, 0, 592, 351, 0, 561, 322, 0, 536, 469, 0, 531, 385, 0, 530, 291, 0, 505, 438, 0, 504, 420, 0, 501, 417,
      0, 500, 354, 0, 499, 260, 0, 474, 407, 0, 473, 389, 0, 472, 450, 0, 471, 449, 0, 470, 386, 0, 468, 229, 0, 443, 390, 0, 442, 358, 0, 441,
      419, 0, 440, 418, 0, 439, 355, 0, 437, 198, 0, 412, 359, 0, 411, 327, 0, 410, 388, 0, 409, 387, 0, 408, 293, 0, 406, 165, 0, 381, 328, 0,
      380, 296, 0, 379, 357, 0, 378, 356, 0, 377, 262, 0, 376, 323, 0, 375, 136, 0, 360, 264, 0, 350, 297, 0, 349, 265, 0, 348, 326, 0, 347, 325,
      0, 346, 231, 0, 345, 292, 0, 344, 105, 0, 330, 263, 0, 329, 320, 0, 319, 235, 0, 318, 234, 0, 317, 233, 0, 316, 294, 0, 315, 200, 0, 314,
      261, 0, 313, 74, 0, 299, 232, 0, 298, 289, 0, 288, 204, 0, 287, 203, 0, 286, 202, 0, 285, 201, 0, 284, 169, 0, 282, 43, 0, 270, 220, 0,
      268, 230, 0, 267, 258, 0, 257, 173, 0, 256, 172, 0, 255, 171, 0, 253, 107, 0, 251, 12, 0, 240, 161, 0, 239, 189, 0, 236, 227, 0, 226, 142,
      0, 224, 140, 0, 223, 170, 0, 222, 76, 0, 210, 160, 0, 209, 130, 0, 206, 168, 0, 205, 90, 0, 199, 177, 0, 195, 111, 0, 194, 141, 0, 193,
      78, 0, 192, 139, 0, 191, 45, 0, 180, 113, 0, 178, 99, 0, 175, 137, 0, 174, 59, 0, 164, 68, 0, 163, 110, 0, 162, 47, 0, 149, 82, 0,
      148, 98, 0, 147, 39, 0, 146, 108, 0, 144, 106, 0, 143, 134, 0, 133, 49, 0, 132, 79, 0, 131, 16, 0, 129, 14, 0, 120, 70, 0, 119, 81,
      0, 118, 10, 0, 117, 67, 0, 116, 37, 0, 115, 77, 0, 112, 103, 0, 102, 18, 0, 101, 48, 0, 88, 50, 0, 87, 8, 0, 86, 36, 0, 85,
      6, 0, 84, 75, 0, 72, 34, 0, 57, 19, 0, 55, 46, 0, 53, 44, 0, 41, 3, 0, 26, 17, 0, 24, 15, 0]
  | 30, 14 => [
      840, 599, 0, 810, 598, 0, 809, 570, 0, 780, 568, 0, 779, 567, 0, 778, 539, 0, 750, 596, 0, 749, 537, 0, 748, 540, 0, 747, 508, 0, 720, 595,
      0, 719, 565, 0, 718, 510, 0, 717, 509, 0, 716, 477, 0, 689, 564, 0, 688, 534, 0, 687, 479, 0, 686, 478, 0, 685, 446, 0, 660, 593, 0, 658,
      533, 0, 657, 503, 0, 656, 448, 0, 655, 447, 0, 654, 415, 0, 630, 592, 0, 629, 562, 0, 627, 502, 0, 626, 480, 0, 625, 417, 0, 624, 416, 0,
      623, 382, 0, 594, 411, 0, 563, 386, 0, 561, 353, 0, 536, 469, 0, 532, 349, 0, 531, 385, 0, 530, 322, 0, 506, 468, 0, 505, 438, 0, 501, 324,
      0, 500, 354, 0, 499, 291, 0, 475, 437, 0, 474, 407, 0, 472, 450, 0, 471, 449, 0, 470, 293, 0, 444, 406, 0, 443, 390, 0, 441, 419, 0, 440,
      418, 0, 439, 262, 0, 420, 295, 0, 412, 359, 0, 410, 388, 0, 409, 387, 0, 408, 231, 0, 389, 380, 0, 381, 328, 0, 379, 357, 0, 378, 356, 0,
      377, 200, 0, 376, 323, 0, 375, 260, 0, 360, 351, 0, 358, 320, 0, 350, 283, 0, 348, 264, 0, 347, 325, 0, 346, 163, 0, 345, 292, 0, 344, 229,
      0, 330, 263, 0, 329, 233, 0, 327, 318, 0, 319, 266, 0, 317, 202, 0, 316, 294, 0, 315, 138, 0, 314, 261, 0, 313, 167, 0, 299, 232, 0, 298,
      289, 0, 296, 287, 0, 288, 235, 0, 286, 171, 0, 284, 107, 0, 282, 136, 0, 270, 220, 0, 267, 258, 0, 265, 150, 0, 257, 204, 0, 255, 109, 0,
      253, 76, 0, 252, 230, 0, 251, 105, 0, 240, 190, 0, 237, 199, 0, 236, 128, 0, 234, 225, 0, 226, 173, 0, 224, 78, 0, 222, 45, 0, 221, 168,
      0, 209, 159, 0, 208, 170, 0, 206, 139, 0, 205, 196, 0, 203, 194, 0, 201, 179, 0, 195, 142, 0, 193, 47, 0, 191, 14, 0, 189, 74, 0, 180,
      113, 0, 178, 70, 0, 177, 127, 0, 175, 137, 0, 174, 165, 0, 172, 134, 0, 164, 97, 0, 162, 16, 0, 158, 43, 0, 149, 41, 0, 148, 110, 0,
      147, 80, 0, 146, 108, 0, 144, 106, 0, 143, 90, 0, 141, 132, 0, 133, 66, 0, 120, 12, 0, 119, 81, 0, 118, 51, 0, 117, 79, 0, 116, 49,
      0, 115, 77, 0, 112, 103, 0, 102, 35, 0, 101, 48, 0, 89, 39, 0, 88, 50, 0, 87, 20, 0, 86, 36, 0, 85, 18, 0, 84, 75, 0, 72,
      34, 0, 71, 4, 0, 60, 22, 0, 59, 9, 0, 58, 8, 0, 57, 19, 0, 55, 46, 0, 26, 17, 0]
  | _, _ => []

private def chordPacking {n : Nat} (j : Nat) (hn : 0 < n) : List (List (Fin n × Fin n)) :=
  ((chordPackingData n j).splitOn 0).filterMap fun row =>
    if row.isEmpty then none
    else some (row.map fun e => (⟨(e-1)/n%n,Nat.mod_lt _ hn⟩,⟨(e-1)%n,Nat.mod_lt _ hn⟩))

private def presentChordCap {n : Nat} (jump : Option (Fin n × Fin n)) (j : Nat) (hn : 0 < n) : Nat :=
  (remainingRimChords n jump).length - (chordPacking j hn).flatten.length + (chordPacking j hn).length

def rowCheck (p : E → E → Bool) : List E → Bool
  | [] => true
  | x :: xs => xs.all (p x) && rowCheck p xs

theorem rowCheck_sound (p : E → E → Bool) (xs : List E) (check : rowCheck p xs = true) :
    xs.Pairwise (fun a b => p a b = true) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp check
    exact List.pairwise_cons.mpr ⟨List.all_eq_true.mp first,ih last⟩

def admissiblePackedChord {n : Nat} (jump : Option (Fin n × Fin n)) (e : Fin n × Fin n) : Bool :=
  decide (e.1 < e.2) && (!rimPair e && !tenJumpPair e) &&
    jump.all (fun r => e != r && !pairWord r e)

theorem admissiblePackedChord_mem {n : Nat} {jump : Option (Fin n × Fin n)}
    {e : Fin n × Fin n} (valid : admissiblePackedChord jump e = true) :
    e ∈ remainingRimChords n jump := by
  obtain ⟨base,cond⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨ord,cost⟩ := Bool.and_eq_true_iff.mp base
  have ed : e ∈ edgePairs n := by
    obtain ⟨u,v⟩ := e
    exact List.mem_flatMap.mpr ⟨u,List.mem_finRange _,List.mem_map.mpr
      ⟨v,List.mem_filter.mpr ⟨List.mem_finRange _,ord⟩,rfl⟩⟩
  have chord : e ∈ chordPairs n := List.mem_filter.mpr ⟨ed,cost⟩
  cases jump with
  | none => exact chord
  | some root => exact List.mem_filter.mpr ⟨chord,cond⟩

private def rimPackingCheck {n : Nat} (jump : Option (Fin n × Fin n)) (j : Nat) (hn : 0 < n) : Bool :=
  let rows := chordPacking j hn
  (rows.all (rowCheck pairWord)) && decide rows.flatten.Nodup &&
    (rows.flatten.all (admissiblePackedChord jump))

private def denseRimBound {n : Nat} (jump : Option (Fin n × Fin n)) (j : Nat) (hn : 0 < n) : Nat :=
  (edgePairs n).countP rimPair + (if jump.isSome then 1 else 0) + presentChordCap jump j hn

theorem remainingRimChords_nodup (n : Nat) (r : Option (Fin n × Fin n)) :
    (remainingRimChords n r).Nodup := by
  cases r
  · exact (edgePairs_nodup n).filter _
  · exact ((edgePairs_nodup n).filter _).filter _

private theorem countP_le_packedRows {n : Nat} {j : Nat} {hn : 0 < n}
    (present : (Fin n × Fin n) → Bool) (jump : Option (Fin n × Fin n))
    (incompatible : ∀ a b, pairWord a b = true → present a = true → present b = false)
    (check : rimPackingCheck jump j hn = true) :
    (remainingRimChords n jump).countP present ≤ presentChordCap jump j hn := by
  let rows := chordPacking j hn
  let rest := remainingRimChords n jump
  let packed := rest.filter rows.flatten.contains
  let other := rest.filter fun e => !rows.flatten.contains e
  obtain ⟨back,hs⟩ := Bool.and_eq_true_iff.mp check
  obtain ⟨pairs,unique⟩ := Bool.and_eq_true_iff.mp back
  have ndA : rows.flatten.Nodup := of_decide_eq_true unique
  have ndB : packed.Nodup := (remainingRimChords_nodup n jump).filter _
  have included : rows.flatten ⊆ rest := fun e he =>
    admissiblePackedChord_mem (List.all_eq_true.mp hs _ he)
  have packedEq : rows.flatten.Perm packed := (List.perm_ext_iff_of_nodup ndA ndB).mpr (by
    intro x
    exact ⟨fun h => List.mem_filter.mpr ⟨included h,List.contains_iff_mem.mpr h⟩,
      fun h => List.contains_iff_mem.mp (List.mem_filter.mp h).2⟩)
  have sumBound (xs : List (List (Fin n × Fin n))) (valid : xs.all (rowCheck pairWord) = true) :
      xs.flatten.countP present ≤ xs.length := by
    induction xs with
    | nil => simp
    | cons row tail ih =>
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp valid
      have x := edge_count_of_pairwise present pairWord incompatible row (rowCheck_sound _ _ a)
      have y := ih b
      simp only [List.flatten_cons,List.countP_append,List.length_cons]
      omega
  have covered := sumBound rows pairs
  rw [packedEq.countP_eq present] at covered
  have split : (packed++other).Perm rest := List.filter_append_perm _ rest
  have count := split.countP_eq present
  rw [List.countP_append] at count
  have sz := split.length_eq
  rw [List.length_append,← packedEq.length_eq] at sz
  have few : other.countP present ≤ other.length := List.countP_le_length
  unfold presentChordCap
  change rest.countP present ≤ rest.length-rows.flatten.length+rows.length
  omega

private theorem edgeCount_le_denseRimBound {G : Graph n} (lo : 12 ≤ n)
    (rim : ∀ i, G.Adj i (cycleStep i 1)) (avoid : ¬ ContainsC11 G)
    (jump : Option (Fin n × Fin n)) (j : Nat) (hn : 0 < n)
    (checked : rimPackingCheck jump j hn = true)
    (known : ∀ e, jump = some e → G.Adj e.1 e.2) :
    G.edgeCount ≤ denseRimBound jump j hn := by
  classical
  let present (e : Fin n × Fin n) := decide (G.Adj e.1 e.2)
  have incompatible (a b) (conflict : pairWord a b = true) (ha : present a = true) : present b = false := by
    obtain ⟨word,valid⟩ := pairWord_sound conflict
    apply decide_eq_false
    intro hb
    exact Graph.forbidden_chords_of_word rim avoid word _ valid (fun e mem => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl
      · exact of_decide_eq_true ha
      · exact hb)
  have bound := countP_le_packedRows present jump incompatible checked
  have corners := Graph.edgeCount_of_rim_and_chords lo rim avoid
  change G.edgeCount = (edgePairs n).countP rimPair + (chordPairs n).countP present at corners
  have excluded (xs : List (Fin n × Fin n)) (nd : xs.Nodup) :
      xs.countP present ≤ (xs.filter fun e => jump.all (fun r => e != r && !pairWord r e)).countP present +
        (if jump.isSome then 1 else 0) := by
    cases jump with
    | none =>
      have eq : (xs.filter fun _ => true) = xs := List.filter_eq_self.mpr (by simp)
      simpa only [Option.all_none,Option.isSome_none,Bool.false_eq_true,ite_false,Nat.add_zero,eq] using
        Nat.le_refl (xs.countP present)
    | some r =>
      let allowed (e : Fin n × Fin n) := e != r && !pairWord r e
      have keep (e : Fin n × Fin n) (h : present e = true) (ne : e ≠ r) : allowed e = true := by
        have nc : pairWord r e = false := by
          cases hpair : pairWord r e with
          | false => rfl
          | true => exact False.elim (Bool.noConfusion (h.symm.trans
              (incompatible r e hpair (decide_eq_true (known r rfl)))))
        simp [allowed,ne,nc]
      have entries : (xs.filter present) ⊆ r :: (xs.filter allowed).filter present := by
        intro e he
        obtain ⟨mem,yes⟩ := List.mem_filter.mp he
        by_cases eq : e = r
        · exact List.mem_cons.mpr (Or.inl eq)
        · exact List.mem_cons.mpr (Or.inr (List.mem_filter.mpr ⟨
            List.mem_filter.mpr ⟨mem,keep e yes eq⟩,yes⟩))
      have good : (xs.filter present).Nodup := nd.filter _
      have size := good.length_le_of_subset entries
      simp only [List.length_cons,← List.countP_eq_length_filter] at size
      exact size
  have nd : (chordPairs n).Nodup := (edgePairs_nodup n).filter _
  have loss := excluded (chordPairs n) nd
  have eq : ((chordPairs n).filter fun e => jump.all (fun r => e != r && !pairWord r e)) =
      remainingRimChords n jump := by cases jump <;> simp [remainingRimChords]
  rw [eq] at loss
  unfold denseRimBound
  omega



private theorem rim26Jump2 :
    rimPackingCheck (n:=26) (some (0,2)) 2 (by decide) = true ∧
      denseRimBound (n:=26) (some (0,2)) 2 (by decide) < 167 := by decide +kernel

private theorem rim26Jump4 :
    rimPackingCheck (n:=26) (some (0,4)) 4 (by decide) = true ∧
      denseRimBound (n:=26) (some (0,4)) 4 (by decide) < 167 := by decide +kernel

private theorem rim26Jump6 :
    rimPackingCheck (n:=26) (some (0,6)) 6 (by decide) = true ∧
      denseRimBound (n:=26) (some (0,6)) 6 (by decide) < 167 := by decide +kernel

private theorem rim26Jump8 :
    rimPackingCheck (n:=26) (some (0,8)) 8 (by decide) = true ∧
      denseRimBound (n:=26) (some (0,8)) 8 (by decide) < 167 := by decide +kernel

private theorem rim26Jump12 :
    rimPackingCheck (n:=26) (some (0,12)) 12 (by decide) = true ∧
      denseRimBound (n:=26) (some (0,12)) 12 (by decide) < 167 := by decide +kernel
private theorem evenRim26 : ∀ j : Fin 26, 2≤j.val → j.val≤13 → j.val%2=0 → j.val≠10 →
    rimPackingCheck (some (0,j)) j.val (by decide) = true ∧ denseRimBound (some (0,j)) j.val (by decide) < 167 := by
  intro j lo hi even notTen
  have cases : j = 2 ∨ j = 4 ∨ j = 6 ∨ j = 8 ∨ j = 12 := by
    have values : j.val = 2 ∨ j.val = 4 ∨ j.val = 6 ∨ j.val = 8 ∨ j.val = 12 := by omega
    rcases values with h | h | h | h | h
    all_goals simp only [Fin.ext_iff, h] <;> decide
  rcases cases with rfl | rfl | rfl | rfl | rfl
  · exact rim26Jump2
  · exact rim26Jump4
  · exact rim26Jump6
  · exact rim26Jump8
  · exact rim26Jump12


section
set_option maxRecDepth 24000
set_option maxHeartbeats 0
private theorem oddRim27 : rimPackingCheck (n:=27) none 0 (by decide) = true ∧ denseRimBound (n:=27) none 0 (by decide) < 180 := by decide +kernel

private theorem rim28Jump2 :
    rimPackingCheck (n:=28) (some (0,2)) 2 (by decide) = true ∧
      denseRimBound (n:=28) (some (0,2)) 2 (by decide) < 194 := by decide +kernel

private theorem rim28Jump4 :
    rimPackingCheck (n:=28) (some (0,4)) 4 (by decide) = true ∧
      denseRimBound (n:=28) (some (0,4)) 4 (by decide) < 194 := by decide +kernel

private theorem rim28Jump6 :
    rimPackingCheck (n:=28) (some (0,6)) 6 (by decide) = true ∧
      denseRimBound (n:=28) (some (0,6)) 6 (by decide) < 194 := by decide +kernel

private theorem rim28Jump8 :
    rimPackingCheck (n:=28) (some (0,8)) 8 (by decide) = true ∧
      denseRimBound (n:=28) (some (0,8)) 8 (by decide) < 194 := by decide +kernel

private theorem rim28Jump12 :
    rimPackingCheck (n:=28) (some (0,12)) 12 (by decide) = true ∧
      denseRimBound (n:=28) (some (0,12)) 12 (by decide) < 194 := by decide +kernel

private theorem rim28Jump14 :
    rimPackingCheck (n:=28) (some (0,14)) 14 (by decide) = true ∧
      denseRimBound (n:=28) (some (0,14)) 14 (by decide) < 194 := by decide +kernel
private theorem evenRim28 : ∀ j : Fin 28, 2≤j.val → j.val≤14 → j.val%2=0 → j.val≠10 →
    rimPackingCheck (some (0,j)) j.val (by decide) = true ∧ denseRimBound (some (0,j)) j.val (by decide) < 194 := by
  intro j lo hi even notTen
  have cases : j = 2 ∨ j = 4 ∨ j = 6 ∨ j = 8 ∨ j = 12 ∨ j = 14 := by
    have values : j.val = 2 ∨ j.val = 4 ∨ j.val = 6 ∨ j.val = 8 ∨ j.val = 12 ∨ j.val = 14 := by omega
    rcases values with h | h | h | h | h | h
    all_goals simp only [Fin.ext_iff, h] <;> decide
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact rim28Jump2
  · exact rim28Jump4
  · exact rim28Jump6
  · exact rim28Jump8
  · exact rim28Jump12
  · exact rim28Jump14


private theorem oddRim29 : rimPackingCheck (n:=29) none 0 (by decide) = true ∧ denseRimBound (n:=29) none 0 (by decide) < 209 := by decide +kernel

private theorem rim30Jump2 :
    rimPackingCheck (n:=30) (some (0,2)) 2 (by decide) = true ∧
      denseRimBound (n:=30) (some (0,2)) 2 (by decide) < 223 := by decide +kernel

private theorem rim30Jump4 :
    rimPackingCheck (n:=30) (some (0,4)) 4 (by decide) = true ∧
      denseRimBound (n:=30) (some (0,4)) 4 (by decide) < 223 := by decide +kernel

private theorem rim30Jump6 :
    rimPackingCheck (n:=30) (some (0,6)) 6 (by decide) = true ∧
      denseRimBound (n:=30) (some (0,6)) 6 (by decide) < 223 := by decide +kernel

private theorem rim30Jump8 :
    rimPackingCheck (n:=30) (some (0,8)) 8 (by decide) = true ∧
      denseRimBound (n:=30) (some (0,8)) 8 (by decide) < 223 := by decide +kernel

private theorem rim30Jump12 :
    rimPackingCheck (n:=30) (some (0,12)) 12 (by decide) = true ∧
      denseRimBound (n:=30) (some (0,12)) 12 (by decide) < 223 := by decide +kernel

private theorem rim30Jump14 :
    rimPackingCheck (n:=30) (some (0,14)) 14 (by decide) = true ∧
      denseRimBound (n:=30) (some (0,14)) 14 (by decide) < 223 := by decide +kernel
private theorem evenRim30 : ∀ j : Fin 30, 2≤j.val → j.val≤15 → j.val%2=0 → j.val≠10 →
    rimPackingCheck (some (0,j)) j.val (by decide) = true ∧ denseRimBound (some (0,j)) j.val (by decide) < 223 := by
  intro j lo hi even notTen
  have cases : j = 2 ∨ j = 4 ∨ j = 6 ∨ j = 8 ∨ j = 12 ∨ j = 14 := by
    have values : j.val = 2 ∨ j.val = 4 ∨ j.val = 6 ∨ j.val = 8 ∨ j.val = 12 ∨ j.val = 14 := by omega
    rcases values with h | h | h | h | h | h
    all_goals simp only [Fin.ext_iff, h] <;> decide
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact rim30Jump2
  · exact rim30Jump4
  · exact rim30Jump6
  · exact rim30Jump8
  · exact rim30Jump12
  · exact rim30Jump14


theorem bipartite_of_near_complete_hamiltonian {G : Graph n} (lo : 26 ≤ n) (hi : n ≤ 30)
    (dense : n*n/4-(if n=29 then 1 else 2) ≤ G.edgeCount)
    (cycle : Fin n → Fin n) (inj : Function.Injective cycle)
    (edges : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1))) (avoid : ¬ ContainsC11 G)
    : G.Bipartite := by
  apply Classical.byContradiction
  intro nonbip
  have cases : n=26 ∨ n=27 ∨ n=28 ∨ n=29 ∨ n=30 := by omega
  have pos : 0 < n := by omega
  have odd (check : rimPackingCheck (n := n) none 0 pos = true ∧
      denseRimBound (n := n) none 0 pos < n*n/4-(if n=29 then 1 else 2)) : False := by
    let H := G.induced cycle
    have hcap := edgeCount_le_denseRimBound (G := H) (by omega) edges
      (fun c => avoid (containsC11_of_induced cycle inj c)) none 0 pos check.1 (by simp)
    rw [Graph.edgeCount_of_spanning_labels G cycle inj] at hcap
    exact Nat.not_lt_of_ge (Nat.le_trans dense hcap) check.2
  have even (parity : n % 2=0)
      (check : ∀ j : Fin n, 2≤j.val → j.val≤n/2 → j.val%2=0 → j.val≠10 →
        rimPackingCheck (some (⟨0,by omega⟩,j)) j.val pos = true ∧
        denseRimBound (some (⟨0,by omega⟩,j)) j.val pos < n*n/4-(if n=29 then 1 else 2)) : False := by
    obtain ⟨f,fInj,rim,j,big,small,jEven,jEdge⟩ :=
      Graph.normalized_hamiltonian_cycle (G := G) (by omega) parity nonbip cycle inj edges
    let H := G.induced f
    have no : ¬ ContainsC11 H := fun c => avoid (containsC11_of_induced f fInj c)
    have jNot : j.val ≠ 10 := by
      intro j10
      have same : cycleStep (⟨0,by omega⟩ : Fin n) 10=j := by
        apply Fin.ext
        change (0+10)%n=j.val
        rw [Nat.zero_add,Nat.mod_eq_of_lt (by omega),j10]
      have noJ := no_ten_jump (G := H) (by omega) rim no ⟨0,by omega⟩
      exact noJ (same.symm ▸ jEdge)
    obtain ⟨valid,strict⟩ := check j big small jEven jNot
    have hcap := edgeCount_le_denseRimBound (G := H) (by omega) rim no
      (some (⟨0,by omega⟩,j)) j.val pos valid (fun e eq => (Option.some.inj eq) ▸ jEdge)
    rw [Graph.edgeCount_of_spanning_labels G f fInj] at hcap
    exact Nat.not_lt_of_ge (Nat.le_trans dense hcap) strict
  rcases cases with rfl | rfl | rfl | rfl | rfl
  · exact even (by decide) evenRim26
  · exact odd oddRim27
  · exact even (by decide) evenRim28
  · exact odd oddRim29
  · exact even (by decide) evenRim30


end


end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option Elab.async false

private theorem quarter_delete_le (n : Nat) (hi : n ≤ 30) :
    (n - 1) * (n - 1) / 4 + (n - 1) / 2 ≤ n * n / 4 := by
  have table : ∀ x : Fin 31, (x.val - 1) * (x.val - 1) / 4 + (x.val - 1) / 2 ≤ x.val * x.val / 4 := by
    decide +kernel
  exact table ⟨n,by omega⟩

theorem edgeCount_le_quarter_of_long_circumference {n : Nat} (G : Graph n)
    (hi : n ≤ 30) (long : G.HasCycleAtLeast 11) (avoid : ¬ ContainsC11 G) :
    G.edgeCount ≤ n * n / 4 := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    let p (m : Nat) := 11 ≤ m ∧ ∃ cycle : Fin m → Fin n, Function.Injective cycle ∧
      ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1))
    obtain ⟨m, ⟨hm, cycle, inj, edges⟩, high⟩ := exists_maximal_nat_of_bound p n long (by
      intro q hp
      obtain ⟨_, f, hf, _⟩ := hp
      exact VertexSubset.order_le ⟨q,f,hf⟩)
    have large : 12 ≤ m := by
      by_cases h : m = 11
      · subst m
        exact False.elim (avoid ⟨cycle,inj,edges⟩)
      · omega
    by_cases spanning : m = n
    · subst m
      exact edgeCount_le_quarter_of_hamiltonian large hi cycle inj edges avoid
    have longest : ¬ G.HasCycleAtLeast (m + 1) := by
      rintro ⟨k,hk,f,hf,he⟩
      have cap := high k ⟨by omega,f,hf,he⟩
      omega
    have nb : m ≤ n := VertexSubset.order_le ⟨m,cycle,inj⟩
    obtain ⟨v, fresh, low⟩ := G.exists_low_degree_outside_longest_cycle cycle
      (by omega) inj edges longest (by omega)
    let rest := outsideVertex v
    let f := inList rest
    let H := G.induced f
    have size : rest.length = n - 1 := by simp [rest]
    have injf : Function.Injective f := inList_injective _ ((List.nodup_finRange n).erase _)
    have hlong : H.HasCycleAtLeast 11 := by
      have h (i : Fin m) : ∃ j, f j = cycle i := exists_inList_of_mem (mem_outsideVertex.mpr (fresh i).symm)
      let label (i : Fin m) := Classical.choose (h i)
      have eq (i : Fin m) : f (label i) = cycle i := Classical.choose_spec (h i)
      refine ⟨m,hm,label,fun i j h => inj ((eq i).symm.trans ((congrArg f h).trans (eq j))),?_⟩
      intro i
      change G.Adj (f (label i)) (f (label (cycleStep i 1)))
      rw [eq,eq]
      exact edges i
    have cap := ih rest.length (by omega) H (by omega) hlong
      (fun c => avoid (containsC11_of_induced f injf c))
    have count : H.edgeCount = G.edgeCountIn rest := by
      rw [← H.edgeCountIn_finRange, G.edgeCountIn_induced f, map_inList_finRange]
    rw [count,size] at cap
    have loss := G.edgeCountIn_erase (List.mem_finRange v)
    change G.edgeCountIn (List.finRange n) = G.edgeCountIn rest + G.degreeIn (List.finRange n) v at loss
    rw [G.edgeCountIn_finRange] at loss
    have arithmetic := quarter_delete_le n hi
    omega

/-- The edge bound needed for each small block of the densest colour. -/
theorem small_block_extremal_bound {G : Graph n} (lo : 11 ≤ n) (hi : n ≤ 30)
    (conn : G.IsTwoConnected) (avoid : ¬ ContainsC11 G) :
    G.edgeCount ≤ cycleFreeEdgeBound n := by
  have table : ∀ k : Fin 31, 11 ≤ k.val →
      k.val * k.val / 4 ≤ cycleFreeEdgeBound k.val ∧
      5 * k.val - 15 ≤ cycleFreeEdgeBound k.val := by decide +kernel
  obtain ⟨quarter,short⟩ := table ⟨n,by omega⟩ lo
  by_cases long : G.HasCycleAtLeast 11
  · exact Nat.le_trans (edgeCount_le_quarter_of_long_circumference G hi long avoid) quarter
  · exact Nat.le_trans (kopylov_eleven lo conn long) short

/-- The extremal edge bound for all $C_{11}$-free graphs of order at
most thirty, including the remainders of clique-ear exclusions. -/
theorem edgeCount_le_cycleFreeEdgeBound {G : Graph n} (hi : n ≤ 30) (avoid : ¬ ContainsC11 G) :
    G.edgeCount ≤ cycleFreeEdgeBound n :=
  edgeCount_le_cycleFreeEdgeBound_of_small_blocks hi avoid
    (fun _ _ lo upper conn no => small_block_extremal_bound lo upper conn no)

/-- A thirty-vertex graph with 223 edges has a spanning block and
minimum degree thirteen, so its circumference is at least 26. -/
theorem has_cycle_at_least_26_of_dense30 {G : Graph 30}
    (dense : 223 ≤ G.edgeCount) (avoid : ¬ ContainsC11 G) : G.HasCycleAtLeast 26 := by
  obtain ⟨D⟩ := G.exists_blockDecomposition
  obtain ⟨b,mem,full⟩ := exists_spanning_block_of_dense30 D avoid dense
    (fun _ _ lo hi conn => small_block_extremal_bound lo hi conn)
  have conn := (D.connected b mem).resolve_left (by omega)
  have inj : Function.Injective (fun i : Fin 30 => b.vertex (Fin.cast full.symm i)) := by
    intro i j eq
    exact Fin.ext (congrArg (@Fin.val b.order) (b.injective eq))
  let f (i : Fin 30) := b.vertex (Fin.cast full.symm i)
  let H := G.induced f
  have Hconn : H.IsTwoConnected := by
    refine ⟨by decide,fun w u v hu hv => ?_⟩
    let lift (i : Fin 30) := Fin.cast full.symm i
    have unswap (i : Fin 30) : Fin.cast full (lift i) = i := Fin.ext rfl
    obtain ⟨d,P,off⟩ := conn.2 (lift w) (lift u) (lift v)
      (fun h => hu (Fin.ext (congrArg (@Fin.val b.order) h))) (fun h => hv (Fin.ext (congrArg (@Fin.val b.order) h)))
    let vertices (i : Fin (d+1)) := Fin.cast full (P.vertex i)
    have ends (i : Fin (d+1)) : lift (vertices i) = P.vertex i := Fin.ext rfl
    exact ⟨d,{
      vertex := vertices
      injective := fun i j eq => P.injective (Fin.ext (congrArg (@Fin.val 30) eq))
      first := (congrArg (Fin.cast full) P.first).trans (unswap u)
      last := (congrArg (Fin.cast full) P.last).trans (unswap v)
      consecutive := by
        intro j
        change G.Adj (b.vertex (lift (vertices j.castSucc))) (b.vertex (lift (vertices j.succ)))
        rw [ends,ends]
        exact P.consecutive j
    }, fun j eq => off j (Fin.ext (congrArg (@Fin.val 30) eq))⟩
  have hEdge := Graph.edgeCount_of_spanning_labels G f inj
  have hDense : 223 ≤ H.edgeCount := hEdge.symm ▸ dense
  have hAvoid : ¬ ContainsC11 H := fun c => avoid (containsC11_of_induced f inj c)
  have minD (v : Fin 30) : 26 ≤ 2*H.degreeIn (List.finRange 30) v := by
    let R := (List.finRange 30).erase v
    let A := H.induced (inList R)
    have sz : R.length=29 := by simp only [R,List.length_erase_of_mem (List.mem_finRange v),List.length_finRange]
    have sub := inList_injective R ((List.nodup_finRange 30).erase v)
    have cap := edgeCount_le_cycleFreeEdgeBound (G := A) (by omega) (fun c => hAvoid (containsC11_of_induced _ sub c))
    have budget : A.edgeCount ≤ 210 := by simpa [sz,cycleFreeEdgeBound] using cap
    have same : A.edgeCount = H.edgeCountIn R := by
      rw [← A.edgeCountIn_finRange,H.edgeCountIn_induced,map_inList_finRange]
    have split := H.edgeCountIn_erase (List.mem_finRange v)
    rw [H.edgeCountIn_finRange] at split
    change H.edgeCount = H.edgeCountIn R + H.degreeIn (List.finRange 30) v at split
    omega
  obtain ⟨m,large,cycle,labelInj,rim⟩ := H.circumference_ge_of_min_degree Hconn (by decide) (by decide) minD
  exact ⟨m,large,f∘cycle,inj.comp labelInj,rim⟩

/-- Enumerate the sublists of a fixed length by their positions. -/
private def selections : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, a :: xs => (selections k xs).map (List.cons a) ++ selections (k+1) xs

private def chooseCount : Nat → Nat → Nat
  | 0, _ => 1
  | _ + 1, 0 => 0
  | k + 1, n + 1 => chooseCount k n + chooseCount (k+1) n

private theorem length_selections (k : Nat) (xs : List α) :
    (selections k xs).length = chooseCount k xs.length := by
  induction xs generalizing k with
  | nil => cases k <;> rfl
  | cons a xs ih =>
    cases k with
    | zero => rfl
    | succ k => simp [selections,chooseCount,ih]

private theorem selection_spec {ys xs : List α} {k : Nat} (h : ys ∈ selections k xs) :
    ys.length = k ∧ ys.Sublist xs := by
  induction xs generalizing ys k with
  | nil => cases k <;> simp_all [selections]
  | cons a xs ih =>
    cases k with
    | zero =>
      simp only [selections,List.mem_singleton] at h
      subst ys
      exact ⟨rfl,List.nil_sublist _⟩
    | succ k =>
      rcases List.mem_append.mp h with first | later
      · obtain ⟨zs,mem,rfl⟩ := List.mem_map.mp first
        obtain ⟨size,sub⟩ := ih mem
        exact ⟨by simp [size],sub.cons_cons a⟩
      · obtain ⟨size,sub⟩ := ih later
        exact ⟨size,sub.cons a⟩

private theorem selections_filter (k : Nat) (xs : List α) (p : α → Bool) :
    selections k (xs.filter p) = (selections k xs).filter (fun ys => ys.all p) := by
  induction xs generalizing k with
  | nil => cases k <;> rfl
  | cons a xs ih =>
    cases k with
    | zero => simp [selections,List.filter_cons,List.all_nil]
    | succ k =>
      cases ha : p a <;>
        simp [selections,ha,ih,List.filter_append,List.filter_map,Function.comp_def,List.all_cons]

private theorem sum_neighbours_flip (xs : List α) (ys : List β) (p : α → β → Bool) :
    (xs.map (fun x => ys.countP (p x))).sum =
      (ys.map (fun y => xs.countP (fun x => p x y))).sum := by
  induction xs with
  | nil =>
    change 0 = (ys.map (Function.const β 0)).sum
    rw [List.map_const,List.sum_replicate_nat,Nat.mul_zero]
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.countP_cons]
    rw [ih]
    clear ih
    induction ys with
    | nil => simp
    | cons y ys ih =>
      simp only [List.countP_cons,List.map_cons,List.sum_cons] at ih ⊢
      omega

private theorem sum_le_of_row_bound (xs : List α) (f : α → Nat) (cap : Nat)
    (each : ∀ x ∈ xs, f x ≤ cap) : (xs.map f).sum ≤ xs.length*cap := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := ih (fun y hy => each y (List.mem_cons_of_mem _ hy))
    have h' := each x (by simp)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

private theorem inducedK55_of_stable_cut {G : Graph n} {A B : List (Fin n)}
    (ndA : A.Nodup) (ndB : B.Nodup) (a5 : 5 ≤ A.length) (b5 : 5 ≤ B.length)
    (disj : ∀ a ∈ A, ∀ b ∈ B, a ≠ b)
    (sA : ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) (sB : ∀ a ∈ B, ∀ b ∈ B, ¬ G.Adj a b)
    (cross : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) :
    ContainsInducedK55 G := by
  let f (i : Fin 5) := inList A (i.castLE a5)
  let g (i : Fin 5) := inList B (i.castLE b5)
  let w : Fin (5+5) → Fin n := Fin.addCases f g
  have fm i : f i ∈ A := inList_mem A _
  have gm i : g i ∈ B := inList_mem B _
  have fi : Function.Injective f := fun i j h =>
    Fin.ext (congrArg (fun i : Fin A.length => i.val) (inList_injective A ndA h))
  have gi : Function.Injective g := fun i j h =>
    Fin.ext (congrArg (fun i : Fin B.length => i.val) (inList_injective B ndB h))
  refine ⟨w,?_,?_⟩
  · intro i j
    change Fin (5+5) at i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [w,Fin.addCases_left,Fin.addCases_right]
    · exact fun h => congrArg _ (fi h)
    · exact fun h => (disj _ (fm _) _ (gm _) h).elim
    · exact fun h => (disj _ (fm _) _ (gm _) h.symm).elim
    · exact fun h => congrArg _ (gi h)
  · intro i j
    change Fin (5+5) at i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [w,Fin.addCases_left,Fin.addCases_right,Fin.val_castAdd,Fin.val_natAdd]
    · exact ⟨fun h => (sA _ (fm _) _ (fm _) h).elim,fun h => by
        rcases h with h | h <;> omega⟩
    · rename_i i j
      exact ⟨fun _ => Or.inl ⟨i.isLt,by omega⟩,fun _ => cross _ (fm _) _ (gm _)⟩
    · rename_i i j
      exact ⟨fun _ => Or.inr ⟨j.isLt,by omega⟩,fun _ => G.symmetric (cross _ (fm _) _ (gm _))⟩
    · exact ⟨fun h => (sB _ (gm _) _ (gm _) h).elim,fun h => by
        rcases h with h | h <;> omega⟩

/-- Count incidences with five neighbours across the cut. Every
selected five-set has at most four common neighbours. -/
theorem five_neighbour_moment {G : Graph n} (A B : List (Fin n))
    (ndA : A.Nodup) (ndB : B.Nodup) (avoid : ¬ContainsInducedK55 G)
    (disj : ∀ a ∈ A, ∀ b ∈ B, a ≠ b)
    (sA : ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) (sB : ∀ a ∈ B, ∀ b ∈ B, ¬ G.Adj a b) :
    (A.map (fun x => chooseCount 5 (G.degreeIn B x))).sum ≤ 4*chooseCount 5 B.length := by
  classical
  let hit (x : Fin n) (Q : List (Fin n)) := Q.all (fun y => decide (G.Adj x y))
  have row x : (selections 5 B).countP (hit x) = chooseCount 5 (G.degreeIn B x) := by
    rw [List.countP_eq_length_filter]
    change ((selections 5 B).filter (fun Q => Q.all (fun y => decide (G.Adj x y)))).length = _
    rw [← selections_filter, length_selections]
    unfold Graph.degreeIn
    rw [List.countP_eq_length_filter]
  have each (Q) (hq : Q ∈ selections 5 B) : A.countP (fun x => hit x Q) ≤ 4 := by
    obtain ⟨q5,sub⟩ := selection_spec hq
    let W := A.filter (fun x => hit x Q)
    have eq : A.countP (fun x => hit x Q) = W.length := List.countP_eq_length_filter
    apply Classical.byContradiction
    intro many
    have subW : W ⊆ A := fun _ h => (List.mem_filter.mp h).1
    have w5 : 5 ≤ W.length := by omega
    apply avoid (inducedK55_of_stable_cut (A := W) (B := Q)
      (ndA.filter _) (ndB.sublist sub) w5 (by omega)
      (fun a ha b hb => disj a (subW ha) b (sub.subset hb))
      (fun a ha b hb => sA a (subW ha) b (subW hb))
      (fun a ha b hb => sB a (sub.subset ha) b (sub.subset hb)) ?_)
    intro a ha b hb
    have bits : Q.all (fun y => decide (G.Adj a y)) = true := (List.mem_filter.mp ha).2
    exact of_decide_eq_true (List.all_eq_true.mp bits b hb)
  have flip := sum_neighbours_flip A (selections 5 B) hit
  rw [List.map_congr_left (fun x _ => row x)] at flip
  rw [flip]
  have cap := sum_le_of_row_bound (selections 5 B) (fun Q => A.countP (fun x => hit x Q)) 4 each
  rw [length_selections,Nat.mul_comm] at cap
  exact cap

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem choose_five_support :
    ∀ q d : Fin 17, chooseCount 5 q.val + chooseCount 4 q.val * d.val ≤
      chooseCount 5 d.val + chooseCount 4 q.val * q.val := by decide +kernel

def momentReject (a b target : Nat) : Prop :=
  let q := target/a
  q ≤ 16 ∧ a*chooseCount 5 q + chooseCount 4 q*target >
    4*chooseCount 5 b + a*(chooseCount 4 q*q)

instance (a b target : Nat) : Decidable (momentReject a b target) := by
  unfold momentReject
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem density_moment_table : ∀ a b : Fin 17, 20 ≤ a.val+b.val →
    densityBound (a.val+b.val)+1 ≤ a.val*b.val →
    let target := densityBound (a.val+b.val)+1
    momentReject a.val b.val target ∨ momentReject b.val a.val target := by decide +kernel

private theorem group3_degreeIn_le_length (G : Graph n) (xs : List (Fin n)) (v : Fin n) :
    G.degreeIn xs v ≤ xs.length := by
  unfold Graph.degreeIn
  exact List.countP_le_length

theorem no_large_bipartite_moment {G : Graph n} (A B : List (Fin n))
    (bcap : B.length ≤ 16) (target : Nat)
    (large : target ≤ (A.map (G.degreeIn B)).sum)
    (moment : (A.map (fun x => chooseCount 5 (G.degreeIn B x))).sum ≤ 4*chooseCount 5 B.length)
    (reject : momentReject A.length B.length target) : False := by
  let q := target/A.length
  let a := chooseCount 5 q
  let b := chooseCount 4 q
  have qcap : q ≤ 16 := reject.1
  have row (d : Nat) (hd : d ≤ 16) :
      a+b*d ≤ chooseCount 5 d+b*q := choose_five_support ⟨q,by omega⟩ ⟨d,by omega⟩
  have support (X : List (Fin n)) :
      X.length*a + b*(X.map (G.degreeIn B)).sum ≤
        (X.map (fun x => chooseCount 5 (G.degreeIn B x))).sum + X.length*(b*q) := by
    induction X with
    | nil => simp
    | cons x xs ih =>
      have edge := row (G.degreeIn B x) (Nat.le_trans (group3_degreeIn_le_length G B x) bcap)
      simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.add_mul,Nat.one_mul,Nat.mul_add]
      omega
  have total := support A
  have more := Nat.mul_le_mul_left b large
  have impossible : A.length*a+b*target > 4*chooseCount 5 B.length+A.length*(b*q) := reject.2
  omega

private theorem edgeCount_le_of_bipartite_moment {G : Graph n} (cap : Nat)
    (independent : ¬ G.HasIndependentSet 17) (biclique : ¬ ContainsInducedK55 G)
    (bip : G.Bipartite)
    (reject : ∀ a b : Fin 17, a.val+b.val=n → cap+1≤a.val*b.val →
      momentReject a.val b.val (cap+1) ∨ momentReject b.val a.val (cap+1)) :
    G.edgeCount ≤ cap := by
  classical
  obtain ⟨side,proper⟩ := bip
  let all := List.finRange n
  let A := all.filter side
  let B := all.filter (fun x => !side x)
  have part : (A ++ B).Perm all := List.filter_append_perm side all
  have total : A.length + B.length = n := by
    simpa only [all,List.length_append,List.length_finRange] using part.length_eq
  obtain ⟨ndA,ndB,disj⟩ := List.nodup_append.mp (part.nodup_iff.mpr (List.nodup_finRange n))
  have hasA (x) (mem : x ∈ A) : side x = true := (List.mem_filter.mp mem).2
  have hasB (x) (mem : x ∈ B) : side x = false := by
    have h := (List.mem_filter.mp mem).2
    simpa using h
  have sA (a) (ha : a ∈ A) (b) (hb : b ∈ A) (edge : G.Adj a b) : False :=
    proper a b edge ((hasA a ha).trans (hasA b hb).symm)
  have sB (a) (ha : a ∈ B) (b) (hb : b ∈ B) (edge : G.Adj a b) : False :=
    proper a b edge ((hasB a ha).trans (hasB b hb).symm)
  have sixteen (L : List (Fin n)) (ndL : L.Nodup)
      (stable : ∀ a ∈ L, ∀ b ∈ L, ¬ G.Adj a b) : L.length ≤ 16 := by
    apply Classical.byContradiction
    intro high
    exact independent (G.hasIndependentSet_of_list L ndL (by omega) stable)
  have la := sixteen A ndA sA
  have lb := sixteen B ndB sB
  have cross := G.edgeCountIn_eq_cross_sum A B sA sB
  rw [G.edgeCountIn_perm part,G.edgeCountIn_finRange] at cross
  have reverse := G.edgeCountIn_eq_cross_sum B A sB sA
  rw [G.edgeCountIn_perm (List.perm_append_comm.trans part),G.edgeCountIn_finRange] at reverse
  have upper := sum_le_of_row_bound A (G.degreeIn B) B.length (fun x _ => group3_degreeIn_le_length G B x)
  apply Classical.byContradiction
  intro dense
  let a : Fin 17 := ⟨A.length,by omega⟩
  let b : Fin 17 := ⟨B.length,by omega⟩
  have high : cap+1 ≤ a.val*b.val := by
    change cap+1 ≤ A.length*B.length
    omega
  have test := reject a b total high
  change momentReject A.length B.length (cap+1) ∨
    momentReject B.length A.length (cap+1) at test
  rcases test with left | right
  · exact no_large_bipartite_moment A B lb (cap+1) (by omega)
      (five_neighbour_moment A B ndA ndB biclique disj sA sB) left
  · exact no_large_bipartite_moment B A la (cap+1) (by omega)
      (five_neighbour_moment B A ndB ndA biclique
        (fun x hx y hy => (disj y hy x hx).symm) sB sA) right



set_option Elab.async false

/-- The bipartite cases of the hereditary density bound. Each part
is an independent set and the two fifth-moment bounds count complete
cuts with five vertices on one side. -/
theorem edgeCount_le_densityBound_of_bipartite {G : Graph n} (large : 20 ≤ n)
    (independent : ¬ G.HasIndependentSet 17)
    (biclique : ¬ ContainsInducedK55 G) (bip : G.Bipartite) : G.edgeCount ≤ densityBound n := by
  apply edgeCount_le_of_bipartite_moment (densityBound n) independent biclique bip
  intro a b eq enough
  have h := density_moment_table a b (by omega) (by rw [eq]; exact enough)
  simpa only [eq] using h

/-- The first density that exceeds Brandt's edge bound at the given order. -/
def baseLongCycleFloor (n : Nat) : Nat := (n-1)*(n-1)/4+2

/-- The two-sided fifth-moment calculation allows these three exceptions
to the Brandt edge bound at the smallest orders with a long cycle. -/
def baseBipartiteCap (n : Nat) : Nat :=
  if n=12 then 33 else if n=13 then 38 else if n=14 then 44 else baseLongCycleFloor n-1

private theorem base_moment_table : ∀ a b : Fin 17, 12≤a.val+b.val → a.val+b.val≤20 →
    let target := baseBipartiteCap (a.val+b.val)+1
    target≤a.val*b.val →
      momentReject a.val b.val target ∨ momentReject b.val a.val target := by decide +kernel

theorem edgeCount_le_baseBipartiteCap {G : Graph n} (lo : 12≤n) (hi : n≤20)
    (independent : ¬ G.HasIndependentSet 17) (biclique : ¬ ContainsInducedK55 G)
    (bip : G.Bipartite) : G.edgeCount ≤ baseBipartiteCap n := by
  apply edgeCount_le_of_bipartite_moment (baseBipartiteCap n) independent biclique bip
  intro a b eq enough
  have h := base_moment_table a b (by omega) (by omega) (by rw [eq]; exact enough)
  simpa only [eq] using h


end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

private theorem containsC11_of_two_paths {G : Graph n} {a b : Fin n} {d e : Nat}
    (left : G.SimplePath d a b) (right : G.SimplePath e b a)
    (hd : 0 < d) (he : 0 < e) (hlength : d + e = 11)
    (hdisjoint : ∀ i j, i.val < d → j.val < e → left.vertex i ≠ right.vertex j) :
    ContainsC11 G := by
  have h := G.cycle_of_two_paths left right hd he hdisjoint
  rw [hlength] at h
  exact h

theorem containsC11_of_exterior_and_interior_paths {G : Graph n}
    {vertices : List (Fin n)} (distinct : vertices.Nodup) {a b u v : Fin n}
    (ha : a ∈ vertices) (hb : b ∈ vertices) (ne : a ≠ b)
    {d k : Nat} (P : G.SimplePath d u v) (outside : ∀ i, P.vertex i ∉ vertices)
    (au : G.Adj a u) (vb : G.Adj v b) (inside : ∃ Q : G.SimplePath k b a, ∀ i, Q.vertex i ∈ vertices)
    (positive : 0 < k) (sum : d + 2 + k = 11) : ContainsC11 G := by
  obtain ⟨i,hi⟩ := exists_inList_of_mem ha
  obtain ⟨j,hj⟩ := exists_inList_of_mem hb
  have labels := inList_injective vertices distinct
  have ne' : i ≠ j := fun h => ne (hi.symm.trans (congrArg (inList vertices) h |>.trans hj))
  obtain ⟨E,inner⟩ := G.attach_exterior_path (inList vertices) labels ne' P
    (fun t l eq => outside t (eq ▸ inList_mem vertices l)) (hi.symm ▸ au) (hj.symm ▸ vb)
  let E' : G.SimplePath (d + 2) a b := E.reframe hi hj
  obtain ⟨Q,Qin⟩ := inside
  apply containsC11_of_two_paths E' Q (by omega) positive sum
  intro t r tend rend eq
  by_cases hzero : t.val = 0
  · have pos : t = 0 := Fin.ext hzero
    have start : E'.vertex t = a := pos ▸ E'.first
    have last : Q.vertex r = Q.vertex (Fin.last k) := eq.symm.trans (start.trans Q.last.symm)
    have impossible := congrArg Fin.val (Q.injective last)
    change r.val = k at impossible
    omega
  · obtain ⟨l,hl⟩ := exists_inList_of_mem (Qin r)
    simp only [E', Graph.SimplePath.reframe] at eq
    exact inner t (by omega) tend l (eq.trans hl.symm)

private theorem map_inList_over_finRange (xs : List α) :
    (List.finRange xs.length).map (inList xs) = xs := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [inList]

private theorem exterior_list {n : Nat} (core : List (Fin n)) (nd : core.Nodup) :
    ∃ R : List (Fin n), R.Nodup ∧ (∀ x ∈ R, x ∉ core) ∧ (∀ x ∉ core, x ∈ R) ∧
      (List.finRange n).Perm (R ++ core) ∧ core.length + R.length = n := by
  obtain ⟨R,ndr,fresh,cover,perm,len⟩ := Graph.partition_around (inList core) (inList_injective core nd)
  rw [map_inList_over_finRange] at perm
  exact ⟨R,ndr,fun x hx hc => by obtain ⟨i,eq⟩ := exists_inList_of_mem hc; exact fresh x hx i eq.symm,
    fun x hx => cover x (fun i eq => hx (eq ▸ inList_mem core i)),perm,len⟩

private theorem path_edge_budget {G : Graph n} {core : List (Fin n)}
    (S : G.ShortestAttachmentPath core) : G.edgeCountIn S.path.vertexList ≤ S.length := by
  classical
  have count (L : List (Fin (S.length+1))) (ordered : L.Pairwise (· < ·)) :
      G.edgeCountIn (L.map S.path.vertex) ≤ L.length-1 := by
    induction L with
    | nil => simp [Graph.edgeCountIn]
    | cons i tail ih =>
      obtain ⟨greater, ord⟩ := List.pairwise_cons.mp ordered
      have prev := ih ord
      let ns := tail.filter (fun j => decide (G.Adj (S.path.vertex i) (S.path.vertex j)))
      have nd : ns.Nodup := (ord.imp fun h => Fin.ne_of_lt h).filter _
      let successor : Fin (S.length+1) := ⟨(i.val+1) % (S.length+1), Nat.mod_lt _ (Nat.succ_pos _)⟩
      have sub : ns ⊆ [successor] := by
        intro j hj
        obtain ⟨ht,he⟩ := List.mem_filter.mp hj
        have min := greater j ht
        have max := S.no_chord (of_decide_eq_true he)
        have eq : j.val = i.val+1 := by change i.val < j.val at min; omega
        apply List.mem_singleton.mpr
        apply Fin.ext
        change j.val = (i.val+1) % (S.length+1)
        rw [← eq,Nat.mod_eq_of_lt j.isLt]
      have nsle := nd.length_le_of_subset sub
      have one : G.degreeIn (tail.map S.path.vertex) (S.path.vertex i) ≤ 1 := by
        rw [Graph.degreeIn,List.countP_map,List.countP_eq_length_filter]
        exact nsle
      cases tail with
      | nil => simp [Graph.edgeCountIn,Graph.degreeIn]
      | cons j tail =>
        change G.degreeIn ((j :: tail).map S.path.vertex) (S.path.vertex i) +
          G.edgeCountIn ((j :: tail).map S.path.vertex) ≤ (i :: j :: tail).length - 1
        simp only [List.length_cons] at prev ⊢
        omega
  have bound := count (List.finRange (S.length+1)) (List.pairwise_lt_finRange _)
  simpa only [Graph.SimplePath.vertexList,List.length_finRange,Nat.add_sub_cancel] using bound

private theorem path_cut_to_core {G : Graph n} {core : List (Fin n)}
    (S : G.ShortestAttachmentPath core) :
    (S.path.vertexList.map (G.degreeIn core)).sum = G.degreeIn core S.start + G.degreeIn core S.finish := by
  classical
  have onlyEnds (L : List (Fin (S.length+1))) (nd : L.Nodup) :
      (L.map (fun j => G.degreeIn core (S.path.vertex j))).sum =
      (if (0 : Fin (S.length+1)) ∈ L then G.degreeIn core S.start else 0) +
      (if Fin.last S.length ∈ L then G.degreeIn core S.finish else 0) := by
    induction L with
    | nil => simp
    | cons i tail ih =>
      obtain ⟨fresh,small⟩ := List.nodup_cons.mp nd
      have rest := ih small
      have ends : (0 : Fin (S.length+1)) ≠ Fin.last S.length := by
        intro h
        have eq := congrArg (fun t : Fin (S.length+1) => t.val) h
        change 0 = S.length at eq
        exact Nat.ne_of_gt S.positive eq.symm
      by_cases l : i = 0
      · subst i
        have first : S.path.vertex (0 : Fin (S.length+1)) = S.start := S.path.first
        simp [List.mem_cons, fresh, rest,first,Ne.symm ends]
      · by_cases r : i = Fin.last S.length
        · subst i
          simp [List.mem_cons,fresh,rest,S.path.last,Ne.symm l,Nat.add_comm]
        · have low : 0 < i.val := by
            apply Nat.pos_of_ne_zero
            exact fun h => l (Fin.ext h)
          have hi : i.val < S.length := by
            exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) (fun h => r (Fin.ext h))
          have hzero : G.degreeIn core (S.path.vertex i) = 0 := by
            apply List.countP_eq_zero.mpr
            exact fun c hc edge => S.no_internal_attachment low hi hc (of_decide_eq_true edge)
          simp [List.mem_cons,rest,Ne.symm l,Ne.symm r,hzero]
  have yes := onlyEnds (List.finRange (S.length+1)) (List.nodup_finRange _)
  rw [Graph.SimplePath.vertexList,List.map_map]
  change (List.finRange (S.length+1) |>.map fun i => G.degreeIn core (S.path.vertex i)).sum = _
  simpa using yes

private theorem whole_edge_budget_with_endpoints {G : Graph n}
    {core : List (Fin n)} (S : G.ShortestAttachmentPath core) (kn : core.Nodup)
    (long : 4 ≤ S.length) :
    ∃ R : List (Fin n), R.Nodup ∧ R.length + S.length + 1 + core.length = n ∧
      (∀ w ∈ R, w ∉ core ∧ ∀ i, S.path.vertex i ≠ w) ∧
      G.edgeCount ≤ G.edgeCountIn core + S.length + G.edgeCountIn R +
        G.degreeIn core S.start + G.degreeIn core S.finish +
        (R.map (fun w => max 3 (G.degreeIn core w))).sum := by
  let rim := S.path.vertexList
  have rn : rim.Nodup := S.path.vertexList_nodup
  have dis (x) (hx : x ∈ rim) (y) (hy : y ∈ core) : x ≠ y := by
    intro eq
    obtain ⟨i,he⟩ := (S.path.mem_vertexList x).mp hx
    exact S.exterior i (he.trans eq ▸ hy)
  have dn : (rim ++ core).Nodup := List.nodup_append.mpr ⟨rn,kn,dis⟩
  obtain ⟨R,nd,ext,_,perm,len⟩ := exterior_list (rim ++ core) dn
  have rl : rim.length = S.length+1 := by simp [rim,Graph.SimplePath.vertexList]
  have rlen : R.length + S.length + 1 + core.length = n := by
    rw [List.length_append,rl] at len
    omega
  have rtype (w) (rw : w ∈ R) : w ∉ core ∧ ∀ i, S.path.vertex i ≠ w := by
    constructor
    · exact fun hw => ext w rw (List.mem_append_right _ hw)
    · intro i eq
      exact ext w rw (List.mem_append_left _ ((S.path.mem_vertexList w).mpr ⟨i,eq⟩))
  refine ⟨R,nd,rlen,rtype,?_⟩
  have p := path_edge_budget S
  have bound (L : List (Fin n)) (sub : L ⊆ R) :
      (L.map (G.degreeIn (rim ++ core))).sum ≤ (L.map (fun w => max 3 (G.degreeIn core w))).sum := by
    induction L with
    | nil => simp
    | cons x tail ih =>
      exact Nat.add_le_add (S.degree_to_core_and_path kn (by omega)
        (rtype x (sub (List.mem_cons_self ..))).1 (rtype x (sub (List.mem_cons_self ..))).2)
        (ih (fun _ ht => sub (List.mem_cons_of_mem _ ht)))
  have rc := bound R (fun _ h => h)
  have total := G.edgeCountIn_perm perm
  rw [G.edgeCountIn_finRange,G.edgeCountIn_append,G.edgeCountIn_append,path_cut_to_core S] at total
  change G.edgeCountIn rim ≤ S.length at p
  change (R.map (G.degreeIn (rim ++ core))).sum ≤ (R.map (fun w => max 3 (G.degreeIn core w))).sum at rc
  omega

private theorem two_contacts_avoiding_pair {G : Graph n} {core : List (Fin n)}
    (nd : core.Nodup) {u : Fin n} (large : 4 ≤ G.degreeIn core u) (a b : Fin n) :
    ∃ x ∈ core, ∃ y ∈ core, G.Adj u x ∧ G.Adj u y ∧ x ≠ y ∧
      x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b := by
  classical
  let ns := core.filter (fun x => decide (G.Adj u x))
  have nsn : ns.Nodup := nd.filter _
  have big : 4 ≤ ns.length := by simpa only [ns,Graph.degreeIn,List.countP_eq_length_filter] using large
  have first : ∃ x ∈ ns, x ≠ a ∧ x ≠ b := by
    apply Classical.byContradiction
    intro no
    have sub : ns ⊆ [a,b] := by
      intro x hx
      by_cases ha : x = a
      · simp [ha]
      · by_cases hb : x = b
        · simp [hb]
        · exact (no ⟨x,hx,ha,hb⟩).elim
    have cap := nsn.length_le_of_subset sub
    simp at cap
    omega
  obtain ⟨x,hx,xa,xb⟩ := first
  have other : ∃ y ∈ ns, y ≠ a ∧ y ≠ b ∧ y ≠ x := by
    apply Classical.byContradiction
    intro no
    have sub : ns ⊆ [a,b,x] := by
      intro y hy
      simp only [List.mem_cons]
      by_cases ea : y = a
      · exact Or.inl ea
      · by_cases eb : y = b
        · exact Or.inr (Or.inl eb)
        · by_cases ex : y = x
          · simp [ex]
          · exact (no ⟨y,hy,ea,eb,ex⟩).elim
    have cap := nsn.length_le_of_subset sub
    simp at cap
    omega
  obtain ⟨y,hy,ya,yb,yx⟩ := other
  obtain ⟨hx',adjx⟩ := List.mem_filter.mp hx
  obtain ⟨hy',adjy⟩ := List.mem_filter.mp hy
  exact ⟨x,hx',y,hy',of_decide_eq_true adjx,of_decide_eq_true adjy,yx.symm,xa,xb,ya,yb⟩

private def threeAttachedEdges (a b : Fin 8) (x y : Fin 11) : Bool :=
  let i := min x.val y.val
  let j := max x.val y.val
  decide ((i < j ∧ j < 8) ∨ (j = 8 ∧ (i = 0 ∨ i = 1)) ∨
    (j = 9 ∧ (i = 2 ∨ i = 3)) ∨ (j = 10 ∧ (i = a.val ∨ i = b.val)))

/-- Paths starting at the first contact of the third inserted vertex. -/
private def threeInsertionWord : Nat → Nat → List (Fin 11)
  | 1, 3 => [1, 8, 0, 4, 5, 6, 7, 2, 9, 3, 10]
  | 1, 4 => [1, 8, 0, 2, 9, 3, 5, 6, 7, 4, 10]
  | 1, 5 => [1, 8, 0, 2, 9, 3, 4, 6, 7, 5, 10]
  | 1, 6 => [1, 8, 0, 2, 9, 3, 4, 5, 7, 6, 10]
  | 1, 7 => [1, 8, 0, 2, 9, 3, 4, 5, 6, 7, 10]
  | 3, 1 => [3, 9, 2, 4, 5, 6, 7, 0, 8, 1, 10]
  | 3, 4 => [3, 9, 2, 0, 8, 1, 5, 6, 7, 4, 10]
  | 3, 5 => [3, 9, 2, 0, 8, 1, 4, 6, 7, 5, 10]
  | 3, 6 => [3, 9, 2, 0, 8, 1, 4, 5, 7, 6, 10]
  | 3, 7 => [3, 9, 2, 0, 8, 1, 4, 5, 6, 7, 10]
  | 4, 1 => [4, 2, 9, 3, 5, 6, 7, 0, 8, 1, 10]
  | 4, 3 => [4, 0, 8, 1, 5, 6, 7, 2, 9, 3, 10]
  | 4, 5 => [4, 0, 8, 1, 2, 9, 3, 6, 7, 5, 10]
  | 4, 6 => [4, 0, 8, 1, 2, 9, 3, 5, 7, 6, 10]
  | 4, 7 => [4, 0, 8, 1, 2, 9, 3, 5, 6, 7, 10]
  | 5, 1 => [5, 2, 9, 3, 4, 6, 7, 0, 8, 1, 10]
  | 5, 3 => [5, 0, 8, 1, 4, 6, 7, 2, 9, 3, 10]
  | 5, 4 => [5, 0, 8, 1, 2, 9, 3, 6, 7, 4, 10]
  | 5, 6 => [5, 0, 8, 1, 2, 9, 3, 4, 7, 6, 10]
  | 5, 7 => [5, 0, 8, 1, 2, 9, 3, 4, 6, 7, 10]
  | 6, 1 => [6, 2, 9, 3, 4, 5, 7, 0, 8, 1, 10]
  | 6, 3 => [6, 0, 8, 1, 4, 5, 7, 2, 9, 3, 10]
  | 6, 4 => [6, 0, 8, 1, 2, 9, 3, 5, 7, 4, 10]
  | 6, 5 => [6, 0, 8, 1, 2, 9, 3, 4, 7, 5, 10]
  | 6, 7 => [6, 0, 8, 1, 2, 9, 3, 4, 5, 7, 10]
  | 7, 1 => [7, 2, 9, 3, 4, 5, 6, 0, 8, 1, 10]
  | 7, 3 => [7, 0, 8, 1, 4, 5, 6, 2, 9, 3, 10]
  | 7, 4 => [7, 0, 8, 1, 2, 9, 3, 5, 6, 4, 10]
  | 7, 5 => [7, 0, 8, 1, 2, 9, 3, 4, 6, 5, 10]
  | 7, 6 => [7, 0, 8, 1, 2, 9, 3, 4, 5, 6, 10]
  | _, _ => []

set_option maxRecDepth 8192 in
private theorem threeAttachedEdges_check : ∀ a b : Fin 8, a ≠ b → a.val ≠ 0 → a.val ≠ 2 →
    b.val ≠ 0 → b.val ≠ 2 →
    checksPath (threeAttachedEdges a b) ⟨a.val,by omega⟩ 10 10
      (threeInsertionWord a.val b.val) = true := by decide +kernel

/-- Three independent choices of outside vertices with four contacts each
already give a cycle using the eight clique vertices. -/
private theorem no_three_large_eightClique_attachments {G : Graph n} (K : Fin 8 → Fin n)
    (inj : Function.Injective K) (clique : ∀ i j, i ≠ j → G.Adj (K i) (K j))
    (avoid : ¬ ContainsC11 G) {u v w : Fin n} (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (uo : u ∉ (List.finRange 8).map K) (vo : v ∉ (List.finRange 8).map K)
    (wo : w ∉ (List.finRange 8).map K)
    (u4 : 4 ≤ G.degreeIn ((List.finRange 8).map K) u)
    (v4 : 4 ≤ G.degreeIn ((List.finRange 8).map K) v)
    (w4 : 4 ≤ G.degreeIn ((List.finRange 8).map K) w) : False := by
  classical
  let core := (List.finRange 8).map K
  have nd : core.Nodup := (List.nodup_finRange _).map _ (fun i j ne e => ne (inj e))
  have cl : core.length = 8 := by simp [core]
  obtain ⟨a,ha,b,hb,ua,ub,ab,_,_,_,_⟩ := two_contacts_avoiding_pair nd u4 u u
  obtain ⟨c,hc,d,hd,vc,vd,cd,ca,cb,da,db⟩ := two_contacts_avoiding_pair nd v4 a b
  obtain ⟨e,he,f,hf,we,wf,ef,ea,ec,fa,fc⟩ := two_contacts_avoiding_pair nd w4 a c
  let first : List (Fin n) := [a,b,c,d]
  let L := first ++ core.filter (fun x => decide (x ∉ first))
  have ndf : first.Nodup := by simp [first,ab,ca.symm,cb.symm,da.symm,db.symm,cd]
  have subset : first ⊆ core := by
    intro x hx
    simp only [first,List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have nL : L.Nodup := List.nodup_append.mpr ⟨ndf,nd.filter _,fun x hx y hy eq =>
    (of_decide_eq_true (List.mem_filter.mp hy).2) (eq ▸ hx)⟩
  have perm : core.Perm L := (List.perm_ext_iff_of_nodup nd nL).mpr (by
    intro x
    constructor
    · intro hx
      by_cases yes : x ∈ first
      · exact List.mem_append_left _ yes
      · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hx,decide_eq_true yes⟩)
    · intro hx
      exact (List.mem_append.mp hx).elim (fun m => subset m) (fun m => (List.mem_filter.mp m).1))
  have len : L.length = 8 := perm.length_eq.symm.trans cl
  let label (i : Fin 8) : Fin n := inList L (i.cast len.symm)
  have li : Function.Injective label := fun i j eq => Fin.ext
    (congrArg (fun t : Fin L.length => t.val) (inList_injective L nL eq))
  have l0 : label 0 = a := rfl
  have l1 : label 1 = b := rfl
  have l2 : label 2 = c := rfl
  have l3 : label 3 = d := rfl
  have lcore (i) : label i ∈ core := perm.mem_iff.mpr (inList_mem _ _)
  have all (x : Fin n) (hx : x ∈ core) : ∃ i, label i = x := by
    obtain ⟨i,hi⟩ := exists_inList_of_mem (perm.mem_iff.mp hx)
    exact ⟨i.cast len,hi⟩
  obtain ⟨i,ei⟩ := all e he
  obtain ⟨j,fj⟩ := all f hf
  have ij : i ≠ j := fun eq => ef (ei.symm.trans ((congrArg label eq).trans fj))
  have i0 : i.val ≠ 0 := fun eq => ea (ei.symm.trans ((congrArg label (Fin.ext eq)).trans l0))
  have i2 : i.val ≠ 2 := fun eq => ec (ei.symm.trans ((congrArg label (Fin.ext eq)).trans l2))
  have j0 : j.val ≠ 0 := fun eq => fa (fj.symm.trans ((congrArg label (Fin.ext eq)).trans l0))
  have j2 : j.val ≠ 2 := fun eq => fc (fj.symm.trans ((congrArg label (Fin.ext eq)).trans l2))
  let lab9 : Fin 9 → Fin n := Fin.lastCases u label
  let lab10 : Fin 10 → Fin n := Fin.lastCases v lab9
  let lab11 : Fin 11 → Fin n := Fin.lastCases w lab10
  have lbase (k : Fin 8) : lab11 ⟨k.val,by have := k.isLt; omega⟩ = label k := by
    have eq : (⟨k.val,by have := k.isLt; omega⟩ : Fin 11) = k.castSucc.castSucc.castSucc := Fin.ext rfl
    simp only [eq,lab11,lab10,lab9,Fin.lastCases_castSucc]
  have lu : lab11 8 = u := by
    rw [show (8 : Fin 11) = (Fin.last 8).castSucc.castSucc from Fin.ext rfl]
    simp only [lab11,lab10,lab9,Fin.lastCases_castSucc,Fin.lastCases_last]
  have lv : lab11 9 = v := by
    rw [show (9 : Fin 11) = (Fin.last 9).castSucc from Fin.ext rfl]
    simp only [lab11,lab10,Fin.lastCases_castSucc,Fin.lastCases_last]
  have lw : lab11 10 = w := Fin.lastCases_last ..
  have l0' : lab11 0 = a := (lbase 0).trans l0
  have l1' : lab11 1 = b := (lbase 1).trans l1
  have l2' : lab11 2 = c := (lbase 2).trans l2
  have l3' : lab11 3 = d := (lbase 3).trans l3
  have fresh9 (x : Fin 9) : lab9 x ≠ v := by
    induction x using Fin.lastCases with
    | last => simpa only [lab9,Fin.lastCases_last] using uv
    | cast x =>
      intro eq
      have same : label x = v := by simpa only [lab9,Fin.lastCases_castSucc] using eq
      exact vo (same ▸ lcore x)
  have fresh10 (x : Fin 10) : lab10 x ≠ w := by
    induction x using Fin.lastCases with
    | last => simpa only [lab10,Fin.lastCases_last] using vw
    | cast x =>
      simp only [lab10,Fin.lastCases_castSucc]
      induction x using Fin.lastCases with
      | last => simpa only [lab9,Fin.lastCases_last] using uw
      | cast x =>
        intro eq
        have same : label x = w := by simpa only [lab9,Fin.lastCases_castSucc] using eq
        exact wo (same ▸ lcore x)
  have labinj : Function.Injective lab11 := injective_lastCases w
    (injective_lastCases v (injective_lastCases u li (fun k eq => uo (eq ▸ lcore k))) fresh9) fresh10
  have edges (x y : Fin 11) (ok : threeAttachedEdges i j x y = true) : G.Adj (lab11 x) (lab11 y) := by
    have ascending (x y : Fin 11) (le : x.val ≤ y.val)
        (ok : threeAttachedEdges i j x y = true) : G.Adj (lab11 x) (lab11 y) := by
      have facts := of_decide_eq_true ok
      change (min x.val y.val < max x.val y.val ∧ max x.val y.val < 8) ∨
        (max x.val y.val = 8 ∧ (min x.val y.val = 0 ∨ min x.val y.val = 1)) ∨
        (max x.val y.val = 9 ∧ (min x.val y.val = 2 ∨ min x.val y.val = 3)) ∨
        (max x.val y.val = 10 ∧ (min x.val y.val = i.val ∨ min x.val y.val = j.val)) at facts
      rw [Nat.min_eq_left le,Nat.max_eq_right le] at facts
      rcases facts with ⟨lt,hi⟩ | ⟨h6,h0 | h1⟩ | ⟨h7,h2 | h3⟩ | ⟨h8,ei' | fj'⟩
      · let x' : Fin 8 := ⟨x.val,by omega⟩
        let y' : Fin 8 := ⟨y.val,hi⟩
        have eeX : lab11 x = label x' := lbase x'
        have eeY : lab11 y = label y' := lbase y'
        rw [eeX,eeY]
        obtain ⟨s,_,es⟩ := List.mem_map.mp (lcore x')
        obtain ⟨t,_,et⟩ := List.mem_map.mp (lcore y')
        rw [← es,← et]
        apply clique
        intro eq
        have q := li (es.symm.trans ((congrArg K eq).trans et))
        exact Nat.ne_of_lt lt (congrArg (fun z : Fin 8 => z.val) q)
      · rw [show y = 8 from Fin.ext h6,show x = 0 from Fin.ext h0,lu,l0']; exact G.symmetric ua
      · rw [show y = 8 from Fin.ext h6,show x = 1 from Fin.ext h1,lu,l1']; exact G.symmetric ub
      · rw [show y = 9 from Fin.ext h7,show x = 2 from Fin.ext h2,lv,l2']; exact G.symmetric vc
      · rw [show y = 9 from Fin.ext h7,show x = 3 from Fin.ext h3,lv,l3']; exact G.symmetric vd
      · rw [show y = 10 from Fin.ext h8,show x = ⟨i.val,by have := i.isLt; omega⟩ from Fin.ext ei',lw,lbase i,ei]; exact G.symmetric we
      · rw [show y = 10 from Fin.ext h8,show x = ⟨j.val,by have := j.isLt; omega⟩ from Fin.ext fj',lw,lbase j,fj]; exact G.symmetric wf
    by_cases le : x.val ≤ y.val
    · exact ascending x y le ok
    · exact G.symmetric (ascending y x (by omega) (by simpa only [threeAttachedEdges,Nat.min_comm,Nat.max_comm] using ok))
  obtain ⟨P,_⟩ := lift_checked_path lab11 labinj (threeAttachedEdges i j) edges _ _ _ _
    (threeAttachedEdges_check i j ij i0 i2 j0 j2)
  exact avoid (containsC11_of_ten_path P (by rw [lw,lbase i,ei]; exact we))

private theorem attachment_sum_bound {α : Type} (xs : List α) (degree : α → Nat) (bonus : Nat)
    (cap : ∀ w ∈ xs, degree w ≤ 3 + bonus) :
    (xs.map (fun w => max 3 (degree w))).sum ≤
      3 * xs.length + bonus * (xs.filter (fun w => decide (4 ≤ degree w))).length := by
  induction xs with
  | nil => simp
  | cons w tail ih =>
    have hw := cap w (List.mem_cons_self ..)
    have ht := ih (fun v hv => cap v (List.mem_cons_of_mem w hv))
    by_cases high : 4 ≤ degree w
    · simp only [List.map_cons,List.sum_cons,List.length_cons,List.filter_cons,decide_eq_true high,
        ite_true,Nat.max_eq_right (show 3 ≤ degree w by omega)]
      rw [Nat.mul_succ bonus]
      omega
    · simp only [List.map_cons,List.sum_cons,List.length_cons,List.filter_cons,decide_eq_false high,
        Bool.false_eq_true,ite_false,Nat.max_eq_left (show degree w ≤ 3 by omega)]
      omega

private def twoDisjointInsertions (x y : Fin 11) : Bool :=
  let i := min x.val y.val
  let j := max x.val y.val
  decide ((i < j ∧ j < 9) ∨ (j = 9 ∧ (i = 0 ∨ i = 1)) ∨ (j = 10 ∧ (i = 2 ∨ i = 3)))

/-- Two disjoint edges of a nine-clique can each accommodate an exterior
vertex. Profiles of size at least four ensure the edges can be chosen disjoint. -/
private theorem no_two_large_nineClique_attachments {G : Graph n} (K : Fin 9 → Fin n)
    (inj : Function.Injective K) (clique : ∀ i j, i ≠ j → G.Adj (K i) (K j))
    (avoid : ¬ ContainsC11 G) {u v : Fin n} (uv : u ≠ v)
    (uo : u ∉ (List.finRange 9).map K) (vo : v ∉ (List.finRange 9).map K)
    (u4 : 4 ≤ G.degreeIn ((List.finRange 9).map K) u)
    (v4 : 4 ≤ G.degreeIn ((List.finRange 9).map K) v) : False := by
  classical
  let core := (List.finRange 9).map K
  have nd : core.Nodup := (List.nodup_finRange _).map _ (fun i j ne e => ne (inj e))
  have cl : core.length = 9 := by simp [core]
  obtain ⟨a,ha,b,hb,ua,ub,ab,_,_,_,_⟩ := two_contacts_avoiding_pair nd u4 u u
  obtain ⟨c,hc,d,hd,vc,vd,cd,ca,cb,da,db⟩ := two_contacts_avoiding_pair nd v4 a b
  let first : List (Fin n) := [a,b,c,d]
  let L := first ++ core.filter (fun x => decide (x ∉ first))
  have ndf : first.Nodup := by simp [first,ab,ca.symm,cb.symm,da.symm,db.symm,cd]
  have subset : first ⊆ core := by
    intro x hx
    simp only [first,List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have nL : L.Nodup := List.nodup_append.mpr ⟨ndf,nd.filter _,fun x hx y hy eq =>
    (of_decide_eq_true (List.mem_filter.mp hy).2) (eq ▸ hx)⟩
  have perm : core.Perm L := (List.perm_ext_iff_of_nodup nd nL).mpr (by
    intro x
    constructor
    · intro hx
      by_cases yes : x ∈ first
      · exact List.mem_append_left _ yes
      · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hx,decide_eq_true yes⟩)
    · intro hx
      exact (List.mem_append.mp hx).elim (fun m => subset m) (fun m => (List.mem_filter.mp m).1))
  have len : L.length = 9 := perm.length_eq.symm.trans cl
  let label (i : Fin 9) : Fin n := inList L (i.cast len.symm)
  have li : Function.Injective label := fun i j eq => Fin.ext
    (congrArg (fun t : Fin L.length => t.val) (inList_injective L nL eq))
  have lcore (i) : label i ∈ core := perm.mem_iff.mpr (inList_mem _ _)
  let lab10 : Fin 10 → Fin n := Fin.lastCases u label
  let lab11 : Fin 11 → Fin n := Fin.lastCases v lab10
  have lbase (k : Fin 9) : lab11 ⟨k.val,by have := k.isLt; omega⟩ = label k := by
    have eq : (⟨k.val,by have := k.isLt; omega⟩ : Fin 11) = k.castSucc.castSucc := Fin.ext rfl
    simp only [eq,lab11,lab10,Fin.lastCases_castSucc]
  have lu : lab11 9 = u := by
    rw [show (9 : Fin 11) = (Fin.last 9).castSucc from Fin.ext rfl]
    simp only [lab11,lab10,Fin.lastCases_castSucc,Fin.lastCases_last]
  have lv : lab11 10 = v := Fin.lastCases_last ..
  have l0 : lab11 0 = a := (lbase 0).trans rfl
  have l1 : lab11 1 = b := (lbase 1).trans rfl
  have l2 : lab11 2 = c := (lbase 2).trans rfl
  have l3 : lab11 3 = d := (lbase 3).trans rfl
  have fresh (x : Fin 10) : lab10 x ≠ v := by
    induction x using Fin.lastCases with
    | last => simpa only [lab10,Fin.lastCases_last] using uv
    | cast x =>
      intro eq
      have same : label x = v := by simpa only [lab10,Fin.lastCases_castSucc] using eq
      exact vo (same ▸ lcore x)
  have labinj : Function.Injective lab11 := injective_lastCases v
    (injective_lastCases u li (fun k eq => uo (eq ▸ lcore k))) fresh
  have coreEdges (i j : Fin 9) (ne : i ≠ j) : G.Adj (label i) (label j) := by
    obtain ⟨s,_,es⟩ := List.mem_map.mp (lcore i)
    obtain ⟨t,_,et⟩ := List.mem_map.mp (lcore j)
    rw [← es,← et]
    exact clique s t (fun eq => ne (li (es.symm.trans ((congrArg K eq).trans et))))
  have edges (x y : Fin 11) (ok : twoDisjointInsertions x y = true) : G.Adj (lab11 x) (lab11 y) := by
    have ascending (x y : Fin 11) (le : x.val ≤ y.val)
        (ok : twoDisjointInsertions x y = true) : G.Adj (lab11 x) (lab11 y) := by
      have facts := of_decide_eq_true ok
      change (min x.val y.val < max x.val y.val ∧ max x.val y.val < 9) ∨
        (max x.val y.val = 9 ∧ (min x.val y.val = 0 ∨ min x.val y.val = 1)) ∨
        (max x.val y.val = 10 ∧ (min x.val y.val = 2 ∨ min x.val y.val = 3)) at facts
      rw [Nat.min_eq_left le,Nat.max_eq_right le] at facts
      rcases facts with ⟨lt,hi⟩ | ⟨h7,h0 | h1⟩ | ⟨h8,h2 | h3⟩
      · let x' : Fin 9 := ⟨x.val,by omega⟩
        let y' : Fin 9 := ⟨y.val,hi⟩
        have eeX : lab11 x = label x' := lbase x'
        have eeY : lab11 y = label y' := lbase y'
        rw [eeX,eeY]
        exact coreEdges x' y' (fun eq => Nat.ne_of_lt lt (congrArg (fun z : Fin 9 => z.val) eq))
      · rw [show y = 9 from Fin.ext h7,show x = 0 from Fin.ext h0,lu,l0]; exact G.symmetric ua
      · rw [show y = 9 from Fin.ext h7,show x = 1 from Fin.ext h1,lu,l1]; exact G.symmetric ub
      · rw [show y = 10 from Fin.ext h8,show x = 2 from Fin.ext h2,lv,l2]; exact G.symmetric vc
      · rw [show y = 10 from Fin.ext h8,show x = 3 from Fin.ext h3,lv,l3]; exact G.symmetric vd
    by_cases le : x.val ≤ y.val
    · exact ascending x y le ok
    · exact G.symmetric (ascending y x (by omega)
        (by simpa only [twoDisjointInsertions,Nat.min_comm,Nat.max_comm] using ok))
  obtain ⟨P,_⟩ := lift_checked_path lab11 labinj twoDisjointInsertions edges
    [0,9,1,2,10,3,4,5,6,7,8] 0 8 10 (by decide)
  exact avoid (containsC11_of_ten_path P (edges 8 0 (by decide)))

theorem degreeIn_le_length (G : Graph n) (xs : List (Fin n)) (x : Fin n) :
    G.degreeIn xs x ≤ xs.length := by
  unfold Graph.degreeIn
  exact List.countP_le_length

private theorem eight_clique_attachment_budget {G : Graph n} (K : Fin 8 → Fin n)
    (inj : Function.Injective K) (clique : ∀ i j, i ≠ j → G.Adj (K i) (K j))
    (avoid : ¬ ContainsC11 G) (xs : List (Fin n))
    (nd : xs.Nodup) (outer : ∀ x ∈ xs, x ∉ (List.finRange 8).map K) :
    (xs.map (fun w => max 3 (G.degreeIn ((List.finRange 8).map K) w))).sum ≤ 3 * xs.length + 10 := by
  let core := (List.finRange 8).map K
  let large := xs.filter (fun a => decide (4 ≤ G.degreeIn core a))
  have atMost : large.length ≤ 2 := by
    apply Classical.byContradiction
    intro more
    have hf : large.Nodup := nd.filter _
    let a := large[0]'(by omega)
    let b := large[1]'(by omega)
    let c := large[2]'(by omega)
    have data (i : Nat) (hi : i < large.length) :
        large[i] ∉ core ∧ 4 ≤ G.degreeIn core large[i] := by
      obtain ⟨xin,xdeg⟩ := List.mem_filter.mp (List.getElem_mem (l := large) hi)
      exact ⟨outer _ xin,of_decide_eq_true xdeg⟩
    have ab : a ≠ b := fun e => by have neq := hf.eq_of_getElem_eq (i := 0) (j := 1) _ _ e; omega
    have ac : a ≠ c := fun e => by have neq := hf.eq_of_getElem_eq (i := 0) (j := 2) _ _ e; omega
    have bc : b ≠ c := fun e => by have neq := hf.eq_of_getElem_eq (i := 1) (j := 2) _ _ e; omega
    exact no_three_large_eightClique_attachments K inj clique avoid ab ac bc
      (data 0 (by omega)).1 (data 1 (by omega)).1 (data 2 (by omega)).1
      (data 0 (by omega)).2 (data 1 (by omega)).2 (data 2 (by omega)).2
  have cl : core.length = 8 := by simp [core]
  have bound := attachment_sum_bound xs (G.degreeIn core) 5 (fun w _ => by
    simpa only [cl] using degreeIn_le_length G core w)
  change (xs.map (fun w => max 3 (G.degreeIn core w))).sum ≤ 3 * xs.length + 5 * large.length at bound
  change (xs.map (fun w => max 3 (G.degreeIn core w))).sum ≤ 3 * xs.length + 10
  omega

private theorem nine_clique_attachment_budget {G : Graph n} (K : Fin 9 → Fin n)
    (inj : Function.Injective K) (clique : ∀ i j, i ≠ j → G.Adj (K i) (K j))
    (avoid : ¬ ContainsC11 G) (xs : List (Fin n)) (nd : xs.Nodup)
    (outer : ∀ x ∈ xs, x ∉ (List.finRange 9).map K) :
    (xs.map (fun w => max 3 (G.degreeIn ((List.finRange 9).map K) w))).sum ≤ 3 * xs.length + 6 := by
  let core := (List.finRange 9).map K
  let large := xs.filter (fun a => decide (4 ≤ G.degreeIn core a))
  have atMost : large.length ≤ 1 := by
    apply Classical.byContradiction
    intro more
    have hf : large.Nodup := nd.filter _
    let a := large[0]'(by omega)
    let b := large[1]'(by omega)
    have data (i : Nat) (hi : i < large.length) :
        large[i] ∉ core ∧ 4 ≤ G.degreeIn core large[i] := by
      obtain ⟨xin,xdeg⟩ := List.mem_filter.mp (List.getElem_mem (l := large) hi)
      exact ⟨outer _ xin,of_decide_eq_true xdeg⟩
    have ab : a ≠ b := fun e => by have neq := hf.eq_of_getElem_eq (i := 0) (j := 1) _ _ e; omega
    exact no_two_large_nineClique_attachments K inj clique avoid ab
      (data 0 (by omega)).1 (data 1 (by omega)).1 (data 0 (by omega)).2 (data 1 (by omega)).2
  have cl : core.length = 9 := by simp [core]
  have bound := attachment_sum_bound xs (G.degreeIn core) 6 (fun w _ => by
    simpa only [cl] using degreeIn_le_length G core w)
  change (xs.map (fun w => max 3 (G.degreeIn core w))).sum ≤ 3 * xs.length + 6 * large.length at bound
  change (xs.map (fun w => max 3 (G.degreeIn core w))).sum ≤ 3 * xs.length + 6
  omega

/-- An exterior edge and its contacts at two distinct clique vertices. -/
def HasThreeEdgeEarOn (G : Graph n) (K : Fin k → Fin n) : Prop :=
  ∃ a b : Fin k, a ≠ b ∧ ∃ u v : Fin n,
    (∀ i, u ≠ K i) ∧ (∀ i, v ≠ K i) ∧
    G.Adj (K a) u ∧ G.Adj u v ∧ G.Adj v (K b)

private theorem short_attachment_path_gives_cycle {G : Graph n} (K : Fin k → Fin n)
    (inj : Function.Injective K) (clique : ∀ i j, i ≠ j → G.Adj (K i) (K j))
    (S : G.ShortestAttachmentPath ((List.finRange k).map K))
    (short : S.length < 9) (comp : 9 - S.length < k) : ContainsC11 G := by
  obtain ⟨i,_,eL⟩ := List.mem_map.mp S.left_mem
  obtain ⟨j,_,eR⟩ := List.mem_map.mp S.right_mem
  have ne : i ≠ j := fun h => S.labels_distinct (eL.symm.trans ((congrArg K h).trans eR))
  obtain ⟨Q,mem⟩ := G.clique_paths K inj clique j i ne.symm
    (length := 9 - S.length) (by omega) comp
  have contain : ∃ Q : G.SimplePath (9 - S.length) S.right S.left,
      ∀ t, Q.vertex t ∈ (List.finRange k).map K :=
    ⟨Q.reframe eR eL,fun t => by
      obtain ⟨s,eq⟩ := mem t
      exact List.mem_map.mpr ⟨s,List.mem_finRange _,eq.symm⟩⟩
  exact containsC11_of_exterior_and_interior_paths ((List.nodup_finRange k).map _
    (fun x y h eq => h (inj eq))) S.left_mem S.right_mem S.labels_distinct S.path S.exterior
    (G.symmetric S.left_edge) S.right_edge contain (by omega) (by omega)

private theorem ends_adjacent_of_shortest_path_one {G : Graph n} {core : List (Fin n)}
    (S : G.ShortestAttachmentPath core) (one : S.length = 1) : G.Adj S.start S.finish := by
  have edge := S.path.consecutive ⟨0,S.positive⟩
  have first : (⟨0,S.positive⟩ : Fin S.length).castSucc = 0 := Fin.ext rfl
  have last : (⟨0,S.positive⟩ : Fin S.length).succ = Fin.last S.length := Fin.ext (by
    change 1 = S.length
    omega)
  have startEq : S.path.vertex (0 : Fin (S.length + 1)) = S.start := S.path.first
  rw [first,last,startEq,S.path.last] at edge
  exact edge

private theorem has_ear_of_shortest_path_one {G : Graph n} {K : Fin k → Fin n}
    (S : G.ShortestAttachmentPath ((List.finRange k).map K))
    (one : S.length = 1) : HasThreeEdgeEarOn G K := by
  obtain ⟨i,_,eL⟩ := List.mem_map.mp S.left_mem
  obtain ⟨j,_,eR⟩ := List.mem_map.mp S.right_mem
  have ne : i ≠ j := fun h => S.labels_distinct (eL.symm.trans ((congrArg K h).trans eR))
  have startEq : S.path.vertex (0 : Fin (S.length + 1)) = S.start := S.path.first
  have edge := ends_adjacent_of_shortest_path_one S one
  refine ⟨i,j,ne,S.start,S.finish,?_,?_,eL.symm ▸ G.symmetric S.left_edge,
    edge,eR.symm ▸ S.right_edge⟩
  · intro q eq
    apply S.exterior 0
    rw [startEq,eq]
    exact List.mem_map.mpr ⟨q,List.mem_finRange _,rfl⟩
  · intro q eq
    apply S.exterior (Fin.last S.length)
    rw [S.path.last,eq]
    exact List.mem_map.mpr ⟨q,List.mem_finRange _,rfl⟩

private def cliqueAttachmentBonus (k : Nat) : Nat :=
  if k = 8 then 10 else 6

private theorem large_clique_attachment_budget {G : Graph n} (K : Fin k → Fin n)
    (inj : Function.Injective K) (clique : ∀ i j, i ≠ j → G.Adj (K i) (K j))
    (size : k = 8 ∨ k = 9) (avoid : ¬ ContainsC11 G) (xs : List (Fin n))
    (nd : xs.Nodup) (outer : ∀ x ∈ xs, x ∉ (List.finRange k).map K) :
    (xs.map (fun w => max 3 (G.degreeIn ((List.finRange k).map K) w))).sum ≤
      3 * xs.length + cliqueAttachmentBonus k := by
  rcases size with rfl | rfl
  · exact eight_clique_attachment_budget K inj clique avoid xs nd outer
  · exact nine_clique_attachment_budget K inj clique avoid xs nd outer

theorem edgeCountIn_le_of_c11_free {G : Graph n} (avoid : ¬ ContainsC11 G)
    (R : List (Fin n)) (nd : R.Nodup) (small : R.length ≤ 30) :
    G.edgeCountIn R ≤ cycleFreeEdgeBound R.length := by
  have cap := edgeCount_le_cycleFreeEdgeBound (G := G.induced (inList R)) small
    (fun h => avoid (containsC11_of_induced _ (inList_injective R nd) h))
  rw [← (G.induced (inList R)).edgeCountIn_finRange, G.edgeCountIn_induced,
    map_inList_over_finRange] at cap
  exact cap

theorem edgeCountIn_zero_of_stable {G : Graph n} {xs : List (Fin n)}
    (h : ∀ u ∈ xs, ∀ v ∈ xs, ¬ G.Adj u v) : G.edgeCountIn xs = 0 := by
  classical
  induction xs with
  | nil => rfl
  | cons u rest ih =>
    have deg : G.degreeIn rest u = 0 := List.countP_eq_zero.mpr fun v hv edge =>
      h u (by simp) v (List.mem_cons_of_mem _ hv) (of_decide_eq_true edge)
    rw [Graph.edgeCountIn,deg,Nat.zero_add]
    exact ih fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)

private theorem neighbour_sum_le_max_sum (G : Graph n) (core xs : List (Fin n)) :
    (xs.map (G.degreeIn core)).sum ≤ (xs.map (fun w => max 3 (G.degreeIn core w))).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x tail ih =>
    exact Nat.add_le_add (Nat.le_max_right 3 (G.degreeIn core x)) ih

set_option maxRecDepth 8192 in
private theorem independent_exterior_table : ∀ (b : Fin 42) (k : Fin 10),
    31 ≤ b.val → (k.val = 8 ∨ k.val = 9) →
    cycleFreeEdgeBound k.val + 3 * (b.val - k.val) + cliqueAttachmentBonus k.val <
      requiredBlockEdges b.val := by decide +kernel

set_option maxRecDepth 8192 in
private theorem long_exterior_table : ∀ (b : Fin 42) (k : Fin 10) (r : Fin 31),
    31 ≤ b.val → (k.val = 8 ∨ k.val = 9) → r.val + 18 ≤ b.val →
    cycleFreeEdgeBound k.val + (b.val - k.val - r.val - 1) + 2 * k.val +
      3 * r.val + cliqueAttachmentBonus k.val + cycleFreeEdgeBound r.val <
        requiredBlockEdges b.val := by decide +kernel

/-- In the dense-block range a clique of order eight or nine forces a
three-edge ear. Long shortest exterior paths leave at most 23 vertices
for the unrestricted extremal bound. -/
theorem three_edge_ear_on_dense_clique {G : Graph n} (lo : 31 ≤ n) (hi : n ≤ 41)
    (conn : G.IsTwoConnected) (avoid : ¬ ContainsC11 G) (dense : requiredBlockEdges n ≤ G.edgeCount)
    (K : Fin k → Fin n) (inj : Function.Injective K) (clique : ∀ i j, i ≠ j → G.Adj (K i) (K j))
    (size : k = 8 ∨ k = 9) : HasThreeEdgeEarOn G K := by
  classical
  let core := (List.finRange k).map K
  have klo : 8 ≤ k := by omega
  have khi : k ≤ 9 := by omega
  have kn : core.Nodup := (List.nodup_finRange k).map _ (fun i j ne eq => ne (inj eq))
  have kl : core.length = k := by simp [core]
  have ec := edgeCountIn_le_of_c11_free avoid core kn (by omega)
  rw [kl] at ec
  have outsideEdge : ∃ u v : Fin n, u ∉ core ∧ v ∉ core ∧ G.Adj u v := by
    apply Classical.byContradiction
    intro none
    obtain ⟨R,nd,outer,_,perm,len⟩ := exterior_list core kn
    have zero : G.edgeCountIn R = 0 := edgeCountIn_zero_of_stable
      (fun u hu v hv uv => none ⟨u,v,outer u hu,outer v hv,uv⟩)
    have cut := large_clique_attachment_budget K inj clique size avoid R nd outer
    have contacts := neighbour_sum_le_max_sum G core R
    have total := G.edgeCountIn_perm perm
    rw [G.edgeCountIn_finRange,G.edgeCountIn_append,zero,Nat.zero_add] at total
    have lt := independent_exterior_table ⟨n,by omega⟩ ⟨k,by omega⟩ lo size
    change cycleFreeEdgeBound k + 3 * (n - k) + cliqueAttachmentBonus k < requiredBlockEdges n at lt
    change (R.map (fun w => max 3 (G.degreeIn core w))).sum ≤
      3 * R.length + cliqueAttachmentBonus k at cut
    rw [kl] at len
    omega
  obtain ⟨u,v,uo,vo,uv⟩ := outsideEdge
  let a : Fin k := ⟨0, by omega⟩
  let b : Fin k := ⟨1, by omega⟩
  have mem (i : Fin k) : K i ∈ core := List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
  have ne : K a ≠ K b := fun eq => by
    have bad := congrArg Fin.val (inj eq)
    change 0 = 1 at bad
    omega
  obtain ⟨S⟩ := G.exists_shortest_attachment_path core conn (mem a) (mem b) ne uo vo uv
  by_cases one : S.length = 1
  · exact has_ear_of_shortest_path_one S one
  have long : 9 ≤ S.length := by
    have pos := S.positive
    apply Nat.le_of_not_gt
    intro short
    exact avoid (short_attachment_path_gives_cycle K inj clique S short (by omega))
  obtain ⟨R,nd,len,outer,budget⟩ := whole_edge_budget_with_endpoints S kn (by omega)
  have edgesR := edgeCountIn_le_of_c11_free avoid R nd (by omega)
  have cut := large_clique_attachment_budget K inj clique size avoid R nd
    (fun x hx => (outer x hx).1)
  change (R.map (fun w => max 3 (G.degreeIn core w))).sum ≤
    3 * R.length + cliqueAttachmentBonus k at cut
  have left := degreeIn_le_length G core S.start
  have right := degreeIn_le_length G core S.finish
  rw [kl] at len left right
  have room : R.length + 18 ≤ n := by omega
  have ar := long_exterior_table ⟨n,by omega⟩ ⟨k,by omega⟩ ⟨R.length,by omega⟩ lo size room
  change cycleFreeEdgeBound k + (n - k - R.length - 1) + 2*k + 3*R.length +
    cliqueAttachmentBonus k + cycleFreeEdgeBound R.length < requiredBlockEdges n at ar
  omega

/-- A nine-clique is excluded at all candidate block orders. -/
theorem no_nineClique_of_dense_block {G : Graph n} (lo : 31 ≤ n) (hi : n ≤ 41)
    (conn : G.IsTwoConnected) (avoid : ¬ ContainsC11 G) (dense : requiredBlockEdges n ≤ G.edgeCount) :
    ¬ G.ContainsClique 9 := by
  rintro ⟨K,inj,clique⟩
  obtain ⟨a,b,ne,u,v,uo,vo,au,uv,vb⟩ :=
    three_edge_ear_on_dense_clique lo hi conn avoid dense K inj clique (Or.inr rfl)
  let P := Graph.SimplePath.one uv
  have out (i : Fin 2) (j : Fin 9) : P.vertex i ≠ K j := by
    change (if i.val = 0 then u else v) ≠ K j
    split
    · exact uo j
    · exact vo j
  obtain ⟨ear,fresh⟩ := G.attach_exterior_path K inj ne P out au vb
  obtain ⟨inside,mem⟩ := G.clique_paths K inj clique b a ne.symm
    (length := 8) (by decide) (by decide)
  apply avoid
  apply containsC11_of_two_paths ear inside (by decide) (by decide) (by decide)
  intro i j hi hj eq
  by_cases zero : i.val = 0
  · have start : ear.vertex i = K a := (show i = 0 from Fin.ext zero) ▸ ear.first
    have last := inside.injective (eq.symm.trans (start.trans inside.last.symm))
    have vals := congrArg Fin.val last
    change j.val = 8 at vals
    omega
  · obtain ⟨q,hq⟩ := mem j
    exact fresh i (by omega) hi q (eq.trans hq)


/-- Ten-vertex paths, packed with one hexadecimal digit per label. Rows
are indexed by exterior distance and columns by unordered end pair. -/
private def eightEarPaths : Array (Array Nat) := #[
  #[
    0x0, 0x2765431980, 0x2765430891, 0x3765421980, 0x3765420891, 0x3765419802, 0x4765321980, 0x4765320891, 0x4765319802,
    0x4765219803, 0x5764321980, 0x5764320891, 0x5764319802, 0x5764219803, 0x5763219804, 0x6754321980, 0x6754320891, 0x6754319802,
    0x6754219803, 0x6753219804, 0x6743219805, 0x7654321980, 0x7654320891, 0x7654319802, 0x7654219803, 0x7653219804, 0x7643219805,
    0x7543219806, 0x8917654320, 0x0, 0x8917654302, 0x8917654203, 0x8917653204, 0x8917643205, 0x8917543206, 0x8916543207,
    0x0, 0x9807654321, 0x9807654312, 0x9807654213, 0x9807653214, 0x9807643215, 0x9807543216, 0x9806543217, 0x9176543208
  ],
  #[
    0x0, 0x265431980, 0x265430891, 0x365421980, 0x365420891, 0x365419802, 0x465321980, 0x465320891, 0x465319802,
    0x465219803, 0x564321980, 0x564320891, 0x564319802, 0x564219803, 0x563219804, 0x654321980, 0x654320891, 0x654319802,
    0x654219803, 0x653219804, 0x643219805, 0x754321980, 0x754320891, 0x754319802, 0x754219803, 0x753219804, 0x743219805,
    0x743219806, 0x891654320, 0x807654321, 0x891654302, 0x891654203, 0x891653204, 0x891643205, 0x891543206, 0x891543207,
    0x917654320, 0x980654321, 0x917654302, 0x917654203, 0x917653204, 0x917643205, 0x917543206, 0x916543207, 0x916543208
  ],
  #[
    0x17654320, 0x27654310, 0x27654301, 0x37654210, 0x37654201, 0x37654102, 0x47653210, 0x47653201, 0x47653102,
    0x47652103, 0x57643210, 0x57643201, 0x57643102, 0x57642103, 0x57632104, 0x67543210, 0x67543201, 0x67543102,
    0x67542103, 0x67532104, 0x67432105, 0x76543210, 0x76543201, 0x76543102, 0x76542103, 0x76532104, 0x76432105,
    0x75432106, 0x89154320, 0x80654321, 0x89154302, 0x89154203, 0x89153204, 0x89143205, 0x89143206, 0x89143207,
    0x91654320, 0x98054321, 0x91654302, 0x91654203, 0x91653204, 0x91643205, 0x91543206, 0x91543207, 0x91543208
  ],
  #[
    0x1654320, 0x2654310, 0x2654301, 0x3654210, 0x3654201, 0x3654102, 0x4653210, 0x4653201, 0x4653102,
    0x4652103, 0x5643210, 0x5643201, 0x5643102, 0x5642103, 0x5632104, 0x6543210, 0x6543201, 0x6543102,
    0x6542103, 0x6532104, 0x6432105, 0x7543210, 0x7543201, 0x7543102, 0x7542103, 0x7532104, 0x7432105,
    0x7432106, 0x8914320, 0x8054321, 0x8914302, 0x8914203, 0x8913204, 0x8913205, 0x8913206, 0x8913207,
    0x9154320, 0x9804321, 0x9154302, 0x9154203, 0x9153204, 0x9143205, 0x9143206, 0x9143207, 0x9143208
  ],
  #[
    0x154320, 0x254310, 0x254301, 0x354210, 0x354201, 0x354102, 0x453210, 0x453201, 0x453102,
    0x452103, 0x543210, 0x543201, 0x543102, 0x542103, 0x532104, 0x643210, 0x643201, 0x643102,
    0x642103, 0x632104, 0x632105, 0x743210, 0x743201, 0x743102, 0x742103, 0x732104, 0x732105,
    0x732106, 0x891320, 0x804321, 0x891302, 0x891203, 0x891204, 0x891205, 0x891206, 0x891207,
    0x914320, 0x980321, 0x914302, 0x914203, 0x913204, 0x913205, 0x913206, 0x913207, 0x913208
  ],
  #[
    0x14320, 0x24310, 0x24301, 0x34210, 0x34201, 0x34102, 0x43210, 0x43201, 0x43102,
    0x42103, 0x53210, 0x53201, 0x53102, 0x52103, 0x52104, 0x63210, 0x63201, 0x63102,
    0x62103, 0x62104, 0x62105, 0x73210, 0x73201, 0x73102, 0x72103, 0x72104, 0x72105,
    0x72106, 0x89120, 0x80321, 0x89102, 0x89103, 0x89104, 0x89105, 0x89106, 0x89107,
    0x91320, 0x98021, 0x91302, 0x91203, 0x91204, 0x91205, 0x91206, 0x91207, 0x91208
  ],
  #[
    0x1320, 0x2310, 0x2301, 0x3210, 0x3201, 0x3102, 0x4210, 0x4201, 0x4102,
    0x4103, 0x5210, 0x5201, 0x5102, 0x5103, 0x5104, 0x6210, 0x6201, 0x6102,
    0x6103, 0x6104, 0x6105, 0x7210, 0x7201, 0x7102, 0x7103, 0x7104, 0x7105,
    0x7106, 0x8910, 0x8021, 0x8012, 0x8013, 0x8014, 0x8015, 0x8016, 0x8017,
    0x9120, 0x9801, 0x9102, 0x9103, 0x9104, 0x9105, 0x9106, 0x9107, 0x9108
  ]
]

private def unpackEarWord (table : Array (Array Nat)) (row size : Nat) (a b : Fin m) :
    List (Fin m) :=
  let i := min a.val b.val
  let j := max a.val b.val
  let code := (table[row]?.getD #[])[j * (j - 1) / 2 + i]?.getD 0
  let path := (List.range size).map fun k =>
    (⟨(((code >>> (4*k)) &&& 15) % m),Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩ : Fin m)
  if a.val ≤ b.val then path else path.reverse

private def eightEarWord (d : Nat) (a b : Fin 10) : List (Fin 10) :=
  unpackEarWord eightEarPaths d (10 - d) a b

private def bareEightEarEdge (a b : Fin 10) : Bool :=
  let i := min a.val b.val
  let j := max a.val b.val
  decide ((i < j ∧ j < 8) ∨ (i = 0 ∧ j = 8) ∨ (i = 1 ∧ j = 9) ∨ (i = 8 ∧ j = 9))

private def eightEarPathCheck (d : Nat) (a b : Fin 10) :=
  checksPath bareEightEarEdge a b (9 - d) (eightEarWord d a b)

set_option maxRecDepth 8192 in
private theorem eightEar_three_contacts_check : ∀ a b c : Fin 10, a ≠ b → a ≠ c → b ≠ c →
    eightEarPathCheck 0 a b = true ∨ eightEarPathCheck 0 a c = true ∨
      eightEarPathCheck 0 b c = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem eightEar_short_path_check : ∀ (d : Fin 7) (a b : Fin 10),
    1 ≤ d.val → a ≠ b → (d.val ≠ 1 ∨ ¬ ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0))) →
    eightEarPathCheck d.val a b = true := by decide +kernel

/-- The labels embed the eight-clique at indices 0–7 and its ear at
indices 8 and 9, with attachments at 0 and 1. -/
structure EightCliqueEarCore (G : Graph n) where
  vertex : Fin 10 → Fin n
  injective : Function.Injective vertex
  edges : ∀ a b, bareEightEarEdge a b = true → G.Adj (vertex a) (vertex b)

private theorem eightCliqueEarCore_of_ear {G : Graph n} {K : Fin 8 → Fin n}
    (inj : Function.Injective K) (clique : ∀ i j, i ≠ j → G.Adj (K i) (K j))
    (ear : HasThreeEdgeEarOn G K) : Nonempty (EightCliqueEarCore G) := by
  classical
  obtain ⟨a,b,ne,u,v,uo,vo,au,uv,vb⟩ := ear
  let core := (List.finRange 8).map K
  let first : List (Fin n) := [K a, K b]
  let L := first ++ core.filter (fun x => decide (x ∉ first))
  have nd : core.Nodup := (List.nodup_finRange _).map _ (fun i j ne eq => ne (inj eq))
  have cl : core.length = 8 := by simp [core]
  have ndf : first.Nodup := by simp [first,ne,inj.ne]
  have subset : first ⊆ core := by
    intro x hx
    simp only [first,List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl <;> exact List.mem_map.mpr ⟨_,List.mem_finRange _,rfl⟩
  have nL : L.Nodup := List.nodup_append.mpr ⟨ndf,nd.filter _,fun x hx y hy eq =>
    (of_decide_eq_true (List.mem_filter.mp hy).2) (eq ▸ hx)⟩
  have perm : core.Perm L := (List.perm_ext_iff_of_nodup nd nL).mpr (by
    intro x
    constructor
    · intro hx
      by_cases yes : x ∈ first
      · exact List.mem_append_left _ yes
      · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hx,decide_eq_true yes⟩)
    · intro hx
      exact (List.mem_append.mp hx).elim (fun m => subset m) (fun m => (List.mem_filter.mp m).1))
  have len : L.length = 8 := perm.length_eq.symm.trans cl
  let label (i : Fin 8) : Fin n := inList L (i.cast len.symm)
  have li : Function.Injective label := fun i j eq => Fin.ext
    (congrArg (fun t : Fin L.length => t.val) (inList_injective L nL eq))
  have l0 : label 0 = K a := rfl
  have l1 : label 1 = K b := rfl
  have lcore (i) : label i ∈ core := perm.mem_iff.mpr (inList_mem _ _)
  have all (x : Fin n) (hx : x ∈ core) : ∃ i, K i = x := by
    obtain ⟨i,_,he⟩ := List.mem_map.mp hx
    exact ⟨i,he⟩
  have freshU (i : Fin 8) : label i ≠ u := by
    obtain ⟨j,he⟩ := all _ (lcore i)
    exact fun eq => uo j (eq.symm.trans he.symm)
  let lab9 : Fin 9 → Fin n := Fin.lastCases u label
  let lab10 : Fin 10 → Fin n := Fin.lastCases v lab9
  have freshV (i : Fin 9) : lab9 i ≠ v := by
    induction i using Fin.lastCases with
    | last => simpa only [lab9,Fin.lastCases_last] using (fun eq => G.loopless u (eq ▸ uv) : u ≠ v)
    | cast i =>
      obtain ⟨j,he⟩ := all _ (lcore i)
      simp only [lab9,Fin.lastCases_castSucc]
      exact fun eq => vo j (eq.symm.trans he.symm)
  have labinj := injective_lastCases v (injective_lastCases u li freshU) freshV
  have lbase (k : Fin 8) : lab10 ⟨k.val,by have := k.isLt; omega⟩ = label k := by
    have eq : (⟨k.val,by have := k.isLt; omega⟩ : Fin 10) = k.castSucc.castSucc := Fin.ext rfl
    simp only [eq,lab10,lab9,Fin.lastCases_castSucc]
  have lu : lab10 8 = u := by
    rw [show (8 : Fin 10) = (Fin.last 8).castSucc from Fin.ext rfl]
    simp only [lab10,lab9,Fin.lastCases_castSucc,Fin.lastCases_last]
  have lv : lab10 9 = v := Fin.lastCases_last ..
  have first0 : lab10 0 = K a := (lbase 0).trans l0
  have first1 : lab10 1 = K b := (lbase 1).trans l1
  have ordered (i j : Fin 10) (le : i.val ≤ j.val) (ok : bareEightEarEdge i j = true) :
      G.Adj (lab10 i) (lab10 j) := by
    have facts := of_decide_eq_true ok
    change (min i.val j.val < max i.val j.val ∧ max i.val j.val < 8) ∨
      (min i.val j.val = 0 ∧ max i.val j.val = 8) ∨
      (min i.val j.val = 1 ∧ max i.val j.val = 9) ∨
      (min i.val j.val = 8 ∧ max i.val j.val = 9) at facts
    rw [Nat.min_eq_left le,Nat.max_eq_right le] at facts
    rcases facts with ⟨lt,j8⟩ | ⟨i0,j8⟩ | ⟨i1,j9⟩ | ⟨i8,j9⟩
    · let i' : Fin 8 := ⟨i.val,by omega⟩
      let j' : Fin 8 := ⟨j.val,j8⟩
      obtain ⟨x,hx⟩ := all _ (lcore i')
      obtain ⟨y,hy⟩ := all _ (lcore j')
      have ei : lab10 i = label i' := lbase i'
      have ej : lab10 j = label j' := lbase j'
      rw [ei,ej,← hx,← hy]
      exact clique x y (fun eq => Nat.ne_of_lt lt (congrArg (fun z : Fin 8 => z.val)
        (li (hx.symm.trans ((congrArg K eq).trans hy)))))
    · rw [show i = 0 from Fin.ext i0,show j = 8 from Fin.ext j8,first0,lu]
      exact au
    · rw [show i = 1 from Fin.ext i1,show j = 9 from Fin.ext j9,first1,lv]
      exact G.symmetric vb
    · rw [show i = 8 from Fin.ext i8,show j = 9 from Fin.ext j9,lu,lv]
      exact uv
  refine ⟨lab10,labinj,fun i j ok => ?_⟩
  by_cases le : i.val ≤ j.val
  · exact ordered i j le ok
  · exact G.symmetric (ordered j i (by omega)
      (by simpa only [bareEightEarEdge,Nat.min_comm,Nat.max_comm] using ok))

private def EightCliqueEarCore.labels {G : Graph n} (C : EightCliqueEarCore G) : List (Fin n) :=
  (List.finRange 10).map C.vertex

private theorem EightCliqueEarCore.labels_nodup {G : Graph n} (C : EightCliqueEarCore G) :
    C.labels.Nodup := (List.nodup_finRange _).map _ (fun _ _ ne eq => ne (C.injective eq))

private theorem EightCliqueEarCore.labels_mem {G : Graph n} (C : EightCliqueEarCore G) (i : Fin 10) :
    C.vertex i ∈ C.labels := List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩

private theorem EightCliqueEarCore.path {G : Graph n} (C : EightCliqueEarCore G)
    {d : Nat} {a b : Fin 10} (ok : eightEarPathCheck d a b = true) :
    ∃ P : G.SimplePath (9-d) (C.vertex a) (C.vertex b), ∀ i, P.vertex i ∈ C.labels := by
  obtain ⟨P,mem⟩ := lift_checked_path C.vertex C.injective bareEightEarEdge C.edges _ a b (9-d) ok
  exact ⟨P,fun i => by obtain ⟨j,eq⟩ := mem i; exact eq ▸ C.labels_mem j⟩

private theorem EightCliqueEarCore.degree_cap {G : Graph n} (C : EightCliqueEarCore G)
    (avoid : ¬ ContainsC11 G) {w : Fin n} (outside : w ∉ C.labels) : G.degreeIn C.labels w ≤ 2 := by
  classical
  apply Classical.byContradiction
  intro high
  let neighbours := C.labels.filter (fun v => decide (G.Adj w v))
  have len : 2 < neighbours.length := by
    simpa only [neighbours,Graph.degreeIn,List.countP_eq_length_filter] using (Nat.lt_of_not_ge high)
  have nd : neighbours.Nodup := C.labels_nodup.filter (fun v => decide (G.Adj w v))
  have data (i : Nat) (hi : i < neighbours.length) :
      ∃ j : Fin 10, C.vertex j = neighbours[i] ∧ G.Adj w (C.vertex j) := by
    obtain ⟨mem,edge⟩ := List.mem_filter.mp (List.getElem_mem (l := neighbours) hi)
    obtain ⟨j,_,eq⟩ := List.mem_map.mp mem
    exact ⟨j,eq,eq.symm ▸ of_decide_eq_true edge⟩
  obtain ⟨i,ei,wi⟩ := data 0 (by omega)
  obtain ⟨j,ej,wj⟩ := data 1 (by omega)
  obtain ⟨k,ek,wk⟩ := data 2 (by omega)
  have dij : i ≠ j := fun eq => by
    have same := ei.symm.trans ((congrArg C.vertex eq).trans ej)
    have neq := nd.eq_of_getElem_eq (i := 0) (j := 1) _ _ same
    omega
  have dik : i ≠ k := fun eq => by
    have same := ei.symm.trans ((congrArg C.vertex eq).trans ek)
    have neq := nd.eq_of_getElem_eq (i := 0) (j := 2) _ _ same
    omega
  have djk : j ≠ k := fun eq => by
    have same := ej.symm.trans ((congrArg C.vertex eq).trans ek)
    have neq := nd.eq_of_getElem_eq (i := 1) (j := 2) _ _ same
    omega
  have incompatible (x y : Fin 10) (ok : eightEarPathCheck 0 x y = true)
      (wx : G.Adj w (C.vertex x)) (wy : G.Adj w (C.vertex y)) : False := by
    obtain ⟨P,inP⟩ := C.path ok
    exact avoid (containsC11_of_nine_path (v := w) P (fun t eq => outside (eq ▸ inP t)) (G.symmetric wy) wx)
  rcases eightEar_three_contacts_check i j k dij dik djk with h | h | h
  · exact incompatible i j h wi wj
  · exact incompatible i k h wi wk
  · exact incompatible j k h wj wk

/-- A disjoint second ear oriented from the first core's label 0 to label 1. -/
def EightCliqueEarCore.HasSecondEar {G : Graph n} (C : EightCliqueEarCore G) : Prop :=
  ∃ a b : Fin n, (∀ i, a ≠ C.vertex i) ∧ (∀ i, b ≠ C.vertex i) ∧
    G.Adj (C.vertex 0) a ∧ G.Adj a b ∧ G.Adj b (C.vertex 1)

theorem sum_map_le {α : Type} (xs : List α) (f : α → Nat) (k : Nat)
    (each : ∀ x ∈ xs, f x ≤ k) : (xs.map f).sum ≤ k * xs.length := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    have e := each x (by simp)
    have tail := ih (fun y hy => each y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

set_option maxRecDepth 8192 in
private theorem single_ear_edge_table : ∀ (b d : Fin 42), 31 ≤ b.val →
    7 ≤ d.val → d.val + 11 ≤ b.val →
    let r := b.val - d.val - 11
    45 + d.val + 4 + 3*r + cycleFreeEdgeBound r < requiredBlockEdges b.val := by decide +kernel

/-- The bare ten-vertex kernel suffices to force a second ear. The edge
budget permits all 45 possible edges on the ten labels. -/
theorem EightCliqueEarCore.second_ear_of_dense_block {G : Graph n} (C : EightCliqueEarCore G)
    (lo : 31 ≤ n) (hi : n ≤ 41) (conn : G.IsTwoConnected)
    (avoid : ¬ ContainsC11 G) (dense : requiredBlockEdges n ≤ G.edgeCount) :
    C.HasSecondEar := by
  classical
  let core := C.labels
  have ndK : core.Nodup := C.labels_nodup
  have lk : core.length = 10 := by simp [core,EightCliqueEarCore.labels]
  have eK := edgeCountIn_le_of_c11_free avoid core ndK (by omega)
  rw [lk] at eK
  change G.edgeCountIn core ≤ 45 at eK
  have outsideEdge : ∃ u v : Fin n, u ∉ core ∧ v ∉ core ∧ G.Adj u v := by
    apply Classical.byContradiction
    intro none
    obtain ⟨R,nd,outer,_,perm,len⟩ := exterior_list core ndK
    have zero : G.edgeCountIn R = 0 := edgeCountIn_zero_of_stable
      (fun u hu v hv uv => none ⟨u,v,outer u hu,outer v hv,uv⟩)
    have cut := sum_map_le R (G.degreeIn core) 2 (fun v hv => C.degree_cap avoid (outer v hv))
    have total := G.edgeCountIn_perm perm
    rw [G.edgeCountIn_finRange,G.edgeCountIn_append,zero,Nat.zero_add] at total
    have table : ∀ b : Fin 42, 31 ≤ b.val → 45 + 2 * (b.val-10) < requiredBlockEdges b.val :=
      by decide +kernel
    have lt := table ⟨n,by omega⟩ lo
    change 45 + 2*(n-10) < requiredBlockEdges n at lt
    rw [lk] at len
    omega
  obtain ⟨u,v,uo,vo,uv⟩ := outsideEdge
  have different : C.vertex 0 ≠ C.vertex 1 := fun h => (by decide : (0 : Fin 10) ≠ 1) (C.injective h)
  obtain ⟨S⟩ := G.exists_shortest_attachment_path core conn
    (C.labels_mem 0) (C.labels_mem 1) different uo vo uv
  obtain ⟨i,_,ei⟩ := List.mem_map.mp S.left_mem
  obtain ⟨j,_,ej⟩ := List.mem_map.mp S.right_mem
  have ne : i ≠ j := fun h => S.labels_distinct (ei.symm.trans ((congrArg C.vertex h).trans ej))
  have startEq : S.path.vertex (0 : Fin (S.length + 1)) = S.start := S.path.first
  have startOut : ∀ i, S.start ≠ C.vertex i := by
    intro q eq
    apply S.exterior 0
    rw [startEq,eq]
    exact C.labels_mem q
  have finishOut : ∀ i, S.finish ≠ C.vertex i := by
    intro q eq
    apply S.exterior (Fin.last S.length)
    rw [S.path.last,eq]
    exact C.labels_mem q
  by_cases short : S.length < 7
  · by_cases permitted : S.length = 1 ∧ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0))
    · have av : G.Adj S.start S.finish := ends_adjacent_of_shortest_path_one S permitted.1
      rcases permitted.2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨S.start,S.finish,startOut,finishOut,ei.symm ▸ G.symmetric S.left_edge,
          av,ej.symm ▸ S.right_edge⟩
      · exact ⟨S.finish,S.start,finishOut,startOut,ej.symm ▸ G.symmetric S.right_edge,
          G.symmetric av,ei.symm ▸ S.left_edge⟩
    have choice : S.length ≠ 1 ∨ ¬ ((j = 0 ∧ i = 1) ∨ (j = 1 ∧ i = 0)) := by
      by_cases one : S.length = 1
      · apply Or.inr
        rintro (⟨hj,hi⟩ | ⟨hj,hi⟩)
        · exact permitted ⟨one,Or.inr ⟨hi,hj⟩⟩
        · exact permitted ⟨one,Or.inl ⟨hi,hj⟩⟩
      · exact Or.inl one
    have checked := eightEar_short_path_check ⟨S.length,short⟩ j i S.positive ne.symm choice
    obtain ⟨P,inside⟩ := C.path checked
    have contained : ∃ P : G.SimplePath (9 - S.length) S.right S.left, ∀ t, P.vertex t ∈ core :=
      ⟨P.reframe ej ei,inside⟩
    exact (avoid (containsC11_of_exterior_and_interior_paths ndK S.left_mem S.right_mem
      S.labels_distinct S.path S.exterior (G.symmetric S.left_edge) S.right_edge contained
      (by omega) (by omega))).elim
  obtain ⟨R,nd,len,outer,budget⟩ := whole_edge_budget_with_endpoints S ndK (by omega)
  rw [lk] at len
  have eR := edgeCountIn_le_of_c11_free avoid R nd (by omega)
  have endA := C.degree_cap avoid (show S.start ∉ core from fun h => S.exterior 0 (startEq.symm ▸ h))
  have endB := C.degree_cap avoid
    (show S.finish ∉ core from fun h => S.exterior (Fin.last S.length) (S.path.last.symm ▸ h))
  change G.degreeIn core S.start ≤ 2 at endA
  change G.degreeIn core S.finish ≤ 2 at endB
  have cut := sum_map_le R (fun w => max 3 (G.degreeIn core w)) 3 (fun w hw =>
    Nat.max_le.mpr ⟨Nat.le_refl _,Nat.le_trans (C.degree_cap avoid (outer w hw).1) (by decide)⟩)
  have dpos : 7 ≤ S.length := by omega
  have room : S.length + 11 ≤ n := by omega
  have ar := single_ear_edge_table ⟨n,by omega⟩ ⟨S.length,by omega⟩ lo dpos room
  change 45 + S.length + 4 + 3 * (n-S.length-11) +
    cycleFreeEdgeBound (n-S.length-11) < requiredBlockEdges n at ar
  rw [show n-S.length-11 = R.length by omega] at ar
  omega

/-- A surviving eight-clique requires two disjoint ears on the same
two clique vertices at every candidate order. -/
theorem two_same_pair_ears_of_dense_eightClique {G : Graph n} (lo : 31 ≤ n) (hi : n ≤ 41)
    (conn : G.IsTwoConnected) (avoid : ¬ ContainsC11 G) (dense : requiredBlockEdges n ≤ G.edgeCount)
    (has : G.ContainsClique 8) : ∃ C : EightCliqueEarCore G, C.HasSecondEar := by
  obtain ⟨K,inj,clique⟩ := has
  have ear := three_edge_ear_on_dense_clique lo hi conn avoid dense K inj clique (Or.inl rfl)
  obtain ⟨C⟩ := eightCliqueEarCore_of_ear inj clique ear
  exact ⟨C,C.second_ear_of_dense_block lo hi conn avoid dense⟩


/-- Packed paths in the bare two-ear core. The last row closes to an
eleven-cycle if the pair is joined by an additional edge. -/
private def twoEarPathWords : Array (Array Nat) := #[
  #[
    0x0, 0x2765431980, 0x2765430891, 0x3765421980, 0x3765420891, 0x3765419802, 0x4765321980, 0x4765320891,
    0x4765319802, 0x4765219803, 0x5764321980, 0x5764320891, 0x5764319802, 0x5764219803, 0x5763219804, 0x6754321980,
    0x6754320891, 0x6754319802, 0x6754219803, 0x6753219804, 0x6743219805, 0x7654321980, 0x7654320891, 0x7654319802,
    0x7654219803, 0x7653219804, 0x7643219805, 0x7543219806, 0x8917654320, 0x0, 0x8917654302, 0x8917654203,
    0x8917653204, 0x8917643205, 0x8917543206, 0x8916543207, 0x0, 0x9807654321, 0x9807654312, 0x9807654213,
    0x9807653214, 0x9807643215, 0x9807543216, 0x9806543217, 0x9176543208, 0xab17654320, 0x0, 0xab17654302,
    0xab17654203, 0xab17653204, 0xab17643205, 0xab17543206, 0xab16543207, 0xab16543208, 0xa076543219, 0x0,
    0xba07654321, 0xba07654312, 0xba07654213, 0xba07653214, 0xba07643215, 0xba07543216, 0xba06543217, 0xb176543208,
    0xba06543219, 0xb17654320a
  ],
  #[
    0x0, 0x265431980, 0x265430891, 0x365421980, 0x365420891, 0x365419802, 0x465321980, 0x465320891,
    0x465319802, 0x465219803, 0x564321980, 0x564320891, 0x564319802, 0x564219803, 0x563219804, 0x654321980,
    0x654320891, 0x654319802, 0x654219803, 0x653219804, 0x643219805, 0x754321980, 0x754320891, 0x754319802,
    0x754219803, 0x753219804, 0x743219805, 0x743219806, 0x891654320, 0x807654321, 0x891654302, 0x891654203,
    0x891653204, 0x891643205, 0x891543206, 0x891543207, 0x917654320, 0x980654321, 0x917654302, 0x917654203,
    0x917653204, 0x917643205, 0x917543206, 0x916543207, 0x916543208, 0xab1654320, 0xa07654321, 0xab1654302,
    0xab1654203, 0xab1653204, 0xab1643205, 0xab1543206, 0xab1543207, 0xab1543208, 0xa06543219, 0xb17654320,
    0xba0654321, 0xb17654302, 0xb17654203, 0xb17653204, 0xb17643205, 0xb17543206, 0xb16543207, 0xb16543208,
    0xba0543219, 0xb1654320a
  ],
  #[
    0x17654320, 0x27654310, 0x27654301, 0x37654210, 0x37654201, 0x37654102, 0x47653210, 0x47653201,
    0x47653102, 0x47652103, 0x57643210, 0x57643201, 0x57643102, 0x57642103, 0x57632104, 0x67543210,
    0x67543201, 0x67543102, 0x67542103, 0x67532104, 0x67432105, 0x76543210, 0x76543201, 0x76543102,
    0x76542103, 0x76532104, 0x76432105, 0x75432106, 0x89154320, 0x80654321, 0x89154302, 0x89154203,
    0x89153204, 0x89143205, 0x89143206, 0x89143207, 0x91654320, 0x98054321, 0x91654302, 0x91654203,
    0x91653204, 0x91643205, 0x91543206, 0x91543207, 0x91543208, 0xab154320, 0xa0654321, 0xab154302,
    0xab154203, 0xab153204, 0xab143205, 0xab143206, 0xab143207, 0xab143208, 0xa0543219, 0xb1654320,
    0xba054321, 0xb1654302, 0xb1654203, 0xb1653204, 0xb1643205, 0xb1543206, 0xb1543207, 0xb1543208,
    0xba043219, 0xb154320a
  ],
  #[
    0x1654320, 0x2654310, 0x2654301, 0x3654210, 0x3654201, 0x3654102, 0x4653210, 0x4653201,
    0x4653102, 0x4652103, 0x5643210, 0x5643201, 0x5643102, 0x5642103, 0x5632104, 0x6543210,
    0x6543201, 0x6543102, 0x6542103, 0x6532104, 0x6432105, 0x7543210, 0x7543201, 0x7543102,
    0x7542103, 0x7532104, 0x7432105, 0x7432106, 0x8914320, 0x8054321, 0x8914302, 0x8914203,
    0x8913204, 0x8913205, 0x8913206, 0x8913207, 0x9154320, 0x9804321, 0x9154302, 0x9154203,
    0x9153204, 0x9143205, 0x9143206, 0x9143207, 0x9143208, 0xab14320, 0xa054321, 0xab14302,
    0xab14203, 0xab13204, 0xab13205, 0xab13206, 0xab13207, 0xab13208, 0xa043219, 0xb154320,
    0xba04321, 0xb154302, 0xb154203, 0xb153204, 0xb143205, 0xb143206, 0xb143207, 0xb143208,
    0xba03219, 0xb14320a
  ],
  #[
    0x154320, 0x254310, 0x254301, 0x354210, 0x354201, 0x354102, 0x453210, 0x453201,
    0x453102, 0x452103, 0x543210, 0x543201, 0x543102, 0x542103, 0x532104, 0x643210,
    0x643201, 0x643102, 0x642103, 0x632104, 0x632105, 0x743210, 0x743201, 0x743102,
    0x742103, 0x732104, 0x732105, 0x732106, 0x891320, 0x804321, 0x891302, 0x891203,
    0x891204, 0x891205, 0x891206, 0x891207, 0x914320, 0x980321, 0x914302, 0x914203,
    0x913204, 0x913205, 0x913206, 0x913207, 0x913208, 0xab1320, 0xa04321, 0xab1302,
    0xab1203, 0xab1204, 0xab1205, 0xab1206, 0xab1207, 0xab1208, 0xa03219, 0xb14320,
    0xba0321, 0xb14302, 0xb14203, 0xb13204, 0xb13205, 0xb13206, 0xb13207, 0xb13208,
    0xba0219, 0xb1320a
  ],
  #[
    0x14320, 0x24310, 0x24301, 0x34210, 0x34201, 0x34102, 0x43210, 0x43201,
    0x43102, 0x42103, 0x53210, 0x53201, 0x53102, 0x52103, 0x52104, 0x63210,
    0x63201, 0x63102, 0x62103, 0x62104, 0x62105, 0x73210, 0x73201, 0x73102,
    0x72103, 0x72104, 0x72105, 0x72106, 0x89120, 0x80321, 0x89102, 0x89103,
    0x89104, 0x89105, 0x89106, 0x89107, 0x91320, 0x98021, 0x91302, 0x91203,
    0x91204, 0x91205, 0x91206, 0x91207, 0x91208, 0xab120, 0xa0321, 0xab102,
    0xab103, 0xab104, 0xab105, 0xab106, 0xab107, 0xab108, 0xa0219, 0xb1320,
    0xba021, 0xb1302, 0xb1203, 0xb1204, 0xb1205, 0xb1206, 0xb1207, 0xb1208,
    0xba019, 0xb120a
  ],
  #[
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x891ba065432, 0x891ba065423,
    0x891ba065324, 0x891ba064325, 0x891ba054326, 0x891ba054327, 0x0, 0x0, 0x980ab165432, 0x980ab165423,
    0x980ab165324, 0x980ab164325, 0x980ab154326, 0x980ab154327, 0x0, 0x0, 0x0, 0xab198065432,
    0xab198065423, 0xab198065324, 0xab198064325, 0xab198054326, 0xab198054327, 0xab176543208, 0xab165432089, 0x0,
    0x0, 0xba089165432, 0xba089165423, 0xba089165324, 0xba089164325, 0xba089154326, 0xba089154327, 0xba065432198,
    0xba076543219, 0x0
  ]
]

private def bareTwoEarEdge (a b : Fin 12) : Bool :=
  let i := min a.val b.val
  let j := max a.val b.val
  decide ((i < j ∧ j < 8) ∨ (i = 0 ∧ (j = 8 ∨ j = 10)) ∨
    (i = 1 ∧ (j = 9 ∨ j = 11)) ∨ (i = 8 ∧ j = 9) ∨ (i = 10 ∧ j = 11))

private def twoEarCheck (row length : Nat) (a b : Fin 12) : Bool :=
  checksPath bareTwoEarEdge a b length (unpackEarWord twoEarPathWords row (length+1) a b)

set_option maxRecDepth 8192 in
private theorem twoEar_nine_path_nonanchors : ∀ a b : Fin 12,
    a ≠ b → a ≠ 0 → a ≠ 1 → b ≠ 0 → b ≠ 1 → twoEarCheck 0 9 a b = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem twoEar_nine_path_to_anchor : ∀ a : Fin 12, a ≠ 0 → a ≠ 1 →
    twoEarCheck 0 9 a 0 = true ∨ twoEarCheck 0 9 a 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem twoEar_short_path_check : ∀ (d : Fin 6) (a b : Fin 12),
    1 ≤ d.val → a ≠ b → (d.val ≠ 1 ∨ ¬ ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0))) →
    twoEarCheck d.val (9 - d.val) a b = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem twoEar_extra_edge_check : ∀ a b : Fin 12,
    (2 ≤ a.val ∧ a.val < 8 ∧ 8 ≤ b.val) ∨
      (8 ≤ a.val ∧ a.val < 10 ∧ 10 ≤ b.val) → twoEarCheck 6 10 a b = true := by
  decide +kernel

private structure TwoEarCore (G : Graph n) where
  label : Fin 12 → Fin n
  injective : Function.Injective label
  edges : ∀ a b, bareTwoEarEdge a b = true → G.Adj (label a) (label b)

private theorem TwoEarCore.path {G : Graph n} (C : TwoEarCore G)
    {d length : Nat} {a b : Fin 12} (valid : twoEarCheck d length a b = true) :
    ∃ P : G.SimplePath length (C.label a) (C.label b),
      ∀ i, P.vertex i ∈ (List.finRange 12).map C.label := by
  obtain ⟨P,inside⟩ := lift_checked_path C.label C.injective bareTwoEarEdge C.edges _ a b length valid
  refine ⟨P,?_⟩
  intro i
  obtain ⟨j,eq⟩ := inside i
  exact List.mem_map.mpr ⟨j,List.mem_finRange _,eq.symm⟩

private theorem TwoEarCore.no_extra_edge {G : Graph n} (C : TwoEarCore G)
    (avoid : ¬ ContainsC11 G) (a b : Fin 12)
    (bad : (2 ≤ a.val ∧ a.val < 8 ∧ 8 ≤ b.val) ∨
      (8 ≤ a.val ∧ a.val < 10 ∧ 10 ≤ b.val)) : ¬ G.Adj (C.label a) (C.label b) := by
  intro edge
  obtain ⟨P,_⟩ := C.path (twoEar_extra_edge_check a b bad)
  exact avoid (containsC11_of_ten_path P (G.symmetric edge))

private def EightCliqueEarCore.cliqueVertices {G : Graph n} (C : EightCliqueEarCore G) : List (Fin n) :=
  (List.finRange 8).map (fun i => C.vertex i.castSucc.castSucc)

private theorem EightCliqueEarCore.cliqueVertices_nodup {G : Graph n} (C : EightCliqueEarCore G) :
    C.cliqueVertices.Nodup :=
  (List.nodup_finRange _).map _ (fun _ _ ne eq =>
    ne (Fin.ext (congrArg (fun i : Fin 10 => i.val) (C.injective eq))))

private theorem EightCliqueEarCore.mem_cliqueVertices {G : Graph n} (C : EightCliqueEarCore G) (i : Fin 8) :
    C.vertex i.castSucc.castSucc ∈ C.cliqueVertices :=
  List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩

private def earInterior {n : Nat} (e : Fin n × Fin n) : List (Fin n) := [e.1,e.2]

private structure EightCliqueEarFamily {G : Graph n} (C : EightCliqueEarCore G) where
  ears : List (Fin n × Fin n)
  distinct : ((ears.flatMap earInterior) ++ C.cliqueVertices).Nodup
  valid : ∀ e ∈ ears, G.Adj e.1 (C.vertex 0) ∧ G.Adj e.2 (C.vertex 1) ∧ G.Adj e.1 e.2

private def EightCliqueEarFamily.core {G : Graph n} {C : EightCliqueEarCore G}
    (F : EightCliqueEarFamily C) : List (Fin n) :=
  (F.ears.flatMap earInterior) ++ C.cliqueVertices

private theorem earInterior_length {n : Nat} (es : List (Fin n × Fin n)) :
    (es.flatMap earInterior).length = 2 * es.length := by
  induction es with
  | nil => rfl
  | cons e t ih => simp [earInterior,ih,Nat.mul_succ]

private theorem EightCliqueEarFamily.core_length {G : Graph n} {E : EightCliqueEarCore G} (F : EightCliqueEarFamily E) :
    F.core.length = 8 + 2 * F.ears.length := by
  rw [EightCliqueEarFamily.core,List.length_append,earInterior_length]
  simp [EightCliqueEarCore.cliqueVertices,Nat.add_comm]

private theorem EightCliqueEarFamily.ear_mem_core {G : Graph n} {E : EightCliqueEarCore G}
    (F : EightCliqueEarFamily E) {e : Fin n × Fin n} (he : e ∈ F.ears) {x : Fin n} (hx : x ∈ earInterior e) :
    x ∈ F.core := List.mem_append_left _ (List.mem_flatMap.mpr ⟨e,he,hx⟩)

private theorem EightCliqueEarFamily.ear_outside_clique {G : Graph n} {E : EightCliqueEarCore G}
    (F : EightCliqueEarFamily E) {e : Fin n × Fin n} (he : e ∈ F.ears) {x : Fin n} (hx : x ∈ earInterior e) :
    x ∉ E.cliqueVertices := fun xc => (List.nodup_append.mp F.distinct).2.2 x
      (List.mem_flatMap.mpr ⟨e,he,hx⟩) x xc rfl

private theorem earPairwise_of_distinct_mem {α : Type} {r : α → α → Prop} {L : List α}
    (pw : L.Pairwise r) (symm : ∀ x y, r x y → r y x) {e f : α} (he : e ∈ L) (hf : f ∈ L)
    (ne : e ≠ f) : r e f := by
  obtain ⟨i,hi,ei⟩ := List.getElem_of_mem he
  obtain ⟨j,hj,fj⟩ := List.getElem_of_mem hf
  have neq : i ≠ j := fun h => ne (ei.symm.trans (h ▸ fj))
  by_cases lt : i < j
  · exact ei ▸ fj ▸ (List.pairwise_iff_getElem.mp pw i j hi hj lt)
  · exact symm _ _ (fj ▸ ei ▸ (List.pairwise_iff_getElem.mp pw j i hj hi (by omega)))

private theorem EightCliqueEarFamily.ears_separate {G : Graph n} {E : EightCliqueEarCore G}
    (F : EightCliqueEarFamily E) {e f : Fin n × Fin n} (he : e ∈ F.ears) (hf : f ∈ F.ears) (ne : e ≠ f)
    {u v : Fin n} (hu : u ∈ earInterior e) (hv : v ∈ earInterior f) : u ≠ v := by
  obtain ⟨_,hs⟩ := List.pairwise_flatMap.mp (List.nodup_append.mp F.distinct).1
  exact earPairwise_of_distinct_mem hs (fun _ _ h u hu v hv => (h v hv u hu).symm) he hf ne u hu v hv

private theorem EightCliqueEarFamily.ears_nodup {G : Graph n} {E : EightCliqueEarCore G} (F : EightCliqueEarFamily E) :
    F.ears.Nodup := by
  obtain ⟨_,hs⟩ := List.pairwise_flatMap.mp (List.nodup_append.mp F.distinct).1
  exact hs.imp (fun {e f} h ef => h e.1 (by simp [earInterior]) f.1 (by simp [earInterior]) (congrArg Prod.fst ef))

private theorem EightCliqueEarFamily.other_ear {G : Graph n} {E : EightCliqueEarCore G}
    (F : EightCliqueEarFamily E) (many : 2 ≤ F.ears.length) {e : Fin n × Fin n} (he : e ∈ F.ears) :
    ∃ f ∈ F.ears, e ≠ f := by
  let tail := F.ears.erase e
  have len : tail.length = F.ears.length - 1 := List.length_erase_of_mem he
  have h : 0 < tail.length := by omega
  let f := tail[0]'h
  obtain ⟨ne,mem⟩ := F.ears_nodup.mem_erase_iff.mp (List.getElem_mem (l := tail) h)
  exact ⟨f,mem,ne.symm⟩

private theorem EightCliqueEarFamily.two_ear_subcore {G : Graph n} {C : EightCliqueEarCore G}
    (F : EightCliqueEarFamily C) {e f : Fin n × Fin n} (he : e ∈ F.ears) (hf : f ∈ F.ears) (ne : e ≠ f) :
    ∃ P : TwoEarCore G, (∀ i : Fin 8, P.label ⟨i.val,by have := i.isLt; omega⟩ =
      C.vertex i.castSucc.castSucc) ∧
      P.label 8 = e.1 ∧ P.label 9 = e.2 ∧ P.label 10 = f.1 ∧ P.label 11 = f.2 ∧
      ((List.finRange 12).map P.label) ⊆ F.core ∧
      (∀ x ∈ C.cliqueVertices ++ earInterior e ++ earInterior f, ∃ i, P.label i = x) := by
  let L := C.cliqueVertices ++ earInterior e ++ earInterior f
  have len : L.length = 12 := by simp [L,earInterior,EightCliqueEarCore.cliqueVertices]
  have mem1 (z : Fin n × Fin n) : z.1 ∈ earInterior z := by simp [earInterior]
  have mem2 (z : Fin n × Fin n) : z.2 ∈ earInterior z := by simp [earInterior]
  have ndPair (z : Fin n × Fin n) (hz : z ∈ F.ears) : (earInterior z).Nodup :=
    (List.pairwise_flatMap.mp (List.nodup_append.mp F.distinct).1).1 _ hz
  have nd : L.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨?_,ndPair f hf,?_⟩
    · apply List.nodup_append.mpr
      exact ⟨C.cliqueVertices_nodup,ndPair e he,fun x hx y hy eq => F.ear_outside_clique he hy (eq ▸ hx)⟩
    · intro x hx y hy eq
      rcases List.mem_append.mp hx with cl | ear
      · exact F.ear_outside_clique hf hy (eq ▸ cl)
      · exact F.ears_separate he hf ne ear hy eq
  let label (i : Fin 12) : Fin n := inList L (i.cast len.symm)
  have inj : Function.Injective label := fun i j eq => Fin.ext
    (congrArg (fun z : Fin L.length => z.val) (inList_injective L nd eq))
  have base (i : Fin 8) : label ⟨i.val,by have := i.isLt; omega⟩ = C.vertex i.castSucc.castSucc := by
    simp only [label,inList,Fin.val_cast,L]
    rw [List.getElem_append_left (by simp [earInterior,EightCliqueEarCore.cliqueVertices]; have := i.isLt; omega),
      List.getElem_append_left (by simp [EightCliqueEarCore.cliqueVertices])]
    simp [EightCliqueEarCore.cliqueVertices]
  have l8 : label 8 = e.1 := rfl
  have l9 : label 9 = e.2 := rfl
  have l10 : label 10 = f.1 := rfl
  have l11 : label 11 = f.2 := rfl
  have l0 : label 0 = C.vertex 0 := base 0
  have l1 : label 1 = C.vertex 1 := base 1
  obtain ⟨e0,e1,e01⟩ := F.valid e he
  obtain ⟨f0,f1,f01⟩ := F.valid f hf
  have ordered (i j : Fin 12) (le : i.val ≤ j.val) (ok : bareTwoEarEdge i j = true) :
      G.Adj (label i) (label j) := by
    have facts := of_decide_eq_true ok
    change (min i.val j.val < max i.val j.val ∧ max i.val j.val < 8) ∨
      (min i.val j.val = 0 ∧ (max i.val j.val = 8 ∨ max i.val j.val = 10)) ∨
      (min i.val j.val = 1 ∧ (max i.val j.val = 9 ∨ max i.val j.val = 11)) ∨
      (min i.val j.val = 8 ∧ max i.val j.val = 9) ∨
      (min i.val j.val = 10 ∧ max i.val j.val = 11) at facts
    rw [Nat.min_eq_left le,Nat.max_eq_right le] at facts
    rcases facts with ⟨lt,j8⟩ | ⟨i0,j8 | j10⟩ | ⟨i1,j9 | j11⟩ | ⟨i8,j9⟩ | ⟨i10,j11⟩
    · let i' : Fin 8 := ⟨i.val,by omega⟩
      let j' : Fin 8 := ⟨j.val,j8⟩
      rw [show label i = _ from base i', show label j = _ from base j']
      apply C.edges
      apply decide_eq_true
      change (min i.val j.val < max i.val j.val ∧ max i.val j.val < 8) ∨ _
      rw [Nat.min_eq_left le,Nat.max_eq_right le]
      exact Or.inl ⟨lt,j8⟩
    · rw [show i = 0 from Fin.ext i0,show j = 8 from Fin.ext j8,l0,l8]; exact G.symmetric e0
    · rw [show i = 0 from Fin.ext i0,show j = 10 from Fin.ext j10,l0,l10]; exact G.symmetric f0
    · rw [show i = 1 from Fin.ext i1,show j = 9 from Fin.ext j9,l1,l9]; exact G.symmetric e1
    · rw [show i = 1 from Fin.ext i1,show j = 11 from Fin.ext j11,l1,l11]; exact G.symmetric f1
    · rw [show i = 8 from Fin.ext i8,show j = 9 from Fin.ext j9,l8,l9]; exact e01
    · rw [show i = 10 from Fin.ext i10,show j = 11 from Fin.ext j11,l10,l11]; exact f01
  let P : TwoEarCore G := ⟨label,inj,fun i j ok => by
    by_cases le : i.val ≤ j.val
    · exact ordered i j le ok
    · exact G.symmetric (ordered j i (by omega)
        (by simpa only [bareTwoEarEdge,Nat.min_comm,Nat.max_comm] using ok))⟩
  refine ⟨P,base,l8,l9,l10,l11,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    have h : label i ∈ L := inList_mem L _
    rcases List.mem_append.mp h with h | hf'
    · rcases List.mem_append.mp h with h | he'
      · exact List.mem_append_right _ h
      · exact F.ear_mem_core he he'
    · exact F.ear_mem_core hf hf'
  · intro x hx
    obtain ⟨i,hi⟩ := exists_inList_of_mem (show x ∈ L from hx)
    exact ⟨i.cast len,hi⟩


private theorem EightCliqueEarFamily.subcore_covering_pair {G : Graph n} {E : EightCliqueEarCore G}
    (F : EightCliqueEarFamily E) (many : 2 ≤ F.ears.length) {x y : Fin n} (hx : x ∈ F.core) (hy : y ∈ F.core) :
    ∃ P : TwoEarCore G, ∃ i j : Fin 12, P.label i = x ∧ P.label j = y ∧
      P.label 0 = E.vertex 0 ∧ P.label 1 = E.vertex 1 ∧ ((List.finRange 12).map P.label) ⊆ F.core := by
  have hit (z : Fin n) (hz : z ∈ F.core) : ∃ e ∈ F.ears, z ∈ E.cliqueVertices ∨ z ∈ earInterior e := by
    rcases List.mem_append.mp hz with here | there
    · obtain ⟨e,he,ez⟩ := List.mem_flatMap.mp here
      exact ⟨e,he,Or.inr ez⟩
    · exact ⟨F.ears[0]'(by omega),List.getElem_mem _,Or.inl there⟩
  obtain ⟨e,he,ex⟩ := hit x hx
  obtain ⟨f,hf,fy⟩ := hit y hy
  have choose (f) (hf : f ∈ F.ears) (ne : e ≠ f)
      (ys : y ∈ E.cliqueVertices ∨ y ∈ earInterior e ∨ y ∈ earInterior f) :
      ∃ P : TwoEarCore G, ∃ i j : Fin 12, P.label i = x ∧ P.label j = y ∧
        P.label 0 = E.vertex 0 ∧ P.label 1 = E.vertex 1 ∧ ((List.finRange 12).map P.label) ⊆ F.core := by
    obtain ⟨P,pl,_,_,_,_,sub,seen⟩ := F.two_ear_subcore he hf ne
    obtain ⟨i,hi⟩ := seen x (List.mem_append_left _ (List.mem_append.mpr ex))
    obtain ⟨j,hj⟩ := seen y (by
      rcases ys with h | h | h
      · exact List.mem_append_left _ (List.mem_append_left _ h)
      · exact List.mem_append_left _ (List.mem_append_right _ h)
      · exact List.mem_append_right _ h)
    exact ⟨P,i,j,hi,hj,pl 0,pl 1,sub⟩
  by_cases eq : e = f
  · subst f
    obtain ⟨f,hf,ne⟩ := F.other_ear many he
    exact choose f hf ne (fy.elim Or.inl (fun h => Or.inr (Or.inl h)))
  · exact choose f hf eq (fy.elim Or.inl (fun h => Or.inr (Or.inr h)))

private theorem EightCliqueEarFamily.degree_le_two {G : Graph n} {E : EightCliqueEarCore G}
    (F : EightCliqueEarFamily E) (many : 2 ≤ F.ears.length) (avoid : ¬ContainsC11 G) {w : Fin n} (wo : w ∉ F.core) :
    G.degreeIn F.core w ≤ 2 := by
  classical
  let N := F.core.filter (fun z => decide (G.Adj w z))
  have nn : N.Nodup := F.distinct.filter _
  have facts {z : Fin n} (hz : z ∈ N) : z ∈ F.core ∧ G.Adj w z :=
    ⟨(List.mem_filter.mp hz).1,of_decide_eq_true (List.mem_filter.mp hz).2⟩
  have close (P : TwoEarCore G) (sub : ((List.finRange 12).map P.label) ⊆ F.core)
      (i j : Fin 12) (valid : twoEarCheck 0 9 i j = true)
      (wi : G.Adj w (P.label i)) (wj : G.Adj w (P.label j)) : False := by
    obtain ⟨Q,mem⟩ := P.path valid
    exact avoid (containsC11_of_nine_path (v := w) Q (fun t eq => wo (eq ▸ sub (mem t))) (G.symmetric wj) wi)
  apply Classical.byContradiction
  intro big
  have len : 3 ≤ N.length := by
    simpa only [N,Graph.degreeIn,List.countP_eq_length_filter] using (show 3 ≤ G.degreeIn F.core w by omega)
  obtain ⟨x,hx,x4,x5⟩ : ∃ x ∈ N, x ≠ E.vertex 0 ∧ x ≠ E.vertex 1 := by
    apply Classical.byContradiction
    intro all
    have short : N ⊆ [E.vertex 0,E.vertex 1] := by
      intro z hz
      by_cases h4 : z = E.vertex 0
      · simp [h4]
      · by_cases h5 : z = E.vertex 1
        · simp [h5]
        · exact (all ⟨z,hz,h4,h5⟩).elim
    have cap := nn.length_le_of_subset short
    simp at cap
    omega
  have only (z : Fin n) (hz : z ∈ N) : z = x ∨ z = E.vertex 0 ∨ z = E.vertex 1 := by
    by_cases eq : z = x
    · exact Or.inl eq
    by_cases h4 : z = E.vertex 0
    · exact Or.inr (Or.inl h4)
    by_cases h5 : z = E.vertex 1
    · exact Or.inr (Or.inr h5)
    obtain ⟨P,i,j,ix,jz,p4,p5,sub⟩ := F.subcore_covering_pair many (facts hx).1 (facts hz).1
    have ne : i ≠ j := fun h => eq (jz.symm.trans (h ▸ ix))
    exact (close P sub i j (twoEar_nine_path_nonanchors i j ne
      (fun h => x4 (ix.symm.trans (h ▸ p4))) (fun h => x5 (ix.symm.trans (h ▸ p5)))
      (fun h => h4 (jz.symm.trans (h ▸ p4))) (fun h => h5 (jz.symm.trans (h ▸ p5))))
      (ix.symm ▸ (facts hx).2) (jz.symm ▸ (facts hz).2)).elim
  have h4 : E.vertex 0 ∈ N := by
    apply Classical.byContradiction
    intro no
    have bound := nn.length_le_of_subset (show N ⊆ [x,E.vertex 1] from fun z hz => by
      rcases only z hz with h | h | h
      · simp [h]
      · exact (no (h ▸ hz)).elim
      · simp [h])
    simp at bound
    omega
  have h5 : E.vertex 1 ∈ N := by
    apply Classical.byContradiction
    intro no
    have bound := nn.length_le_of_subset (show N ⊆ [x,E.vertex 0] from fun z hz => by
      rcases only z hz with h | h | h
      · simp [h]
      · simp [h]
      · exact (no (h ▸ hz)).elim)
    simp at bound
    omega
  obtain ⟨P,i,_,ix,_,p4,p5,sub⟩ := F.subcore_covering_pair many (facts hx).1 (facts h4).1
  have wi : G.Adj w (P.label i) := ix.symm ▸ (facts hx).2
  rcases twoEar_nine_path_to_anchor i (fun h => x4 (ix.symm.trans (h ▸ p4)))
    (fun h => x5 (ix.symm.trans (h ▸ p5))) with q | q
  · exact close P sub i 0 q wi (p4.symm ▸ (facts h4).2)
  · exact close P sub i 1 q wi (p5.symm ▸ (facts h5).2)

private theorem ear_family_edge_budget {G : Graph n}
    (avoid : ¬ContainsC11 G) (clique : List (Fin n)) (ln : clique.length = 8)
    (nd : clique.Nodup) (ears : List (Fin n × Fin n))
    (separated : ears.Pairwise (fun a b => ∀ u ∈ [a.1,a.2], ∀ v ∈ [b.1,b.2], ¬ G.Adj u v))
    (contacts : ∀ e ∈ ears, G.degreeIn clique e.1 ≤ 2 ∧ G.degreeIn clique e.2 ≤ 2) :
    G.edgeCountIn ((ears.flatMap fun e => [e.1,e.2]) ++ clique) ≤ 28 + 5 * ears.length := by
  classical
  let vertices (es : List (Fin n × Fin n)) := es.flatMap earInterior
  have inside (es : List (Fin n × Fin n))
      (sep : es.Pairwise (fun a b => ∀ u ∈ [a.1,a.2], ∀ v ∈ [b.1,b.2], ¬ G.Adj u v)) :
      G.edgeCountIn (vertices es) ≤ es.length := by
    induction es with
    | nil => exact Nat.le_refl 0
    | cons e rest ih =>
      obtain ⟨cross,tail⟩ := List.pairwise_cons.mp sep
      have eRest := ih tail
      have ePair : G.edgeCountIn [e.1,e.2] ≤ 1 := by
        have d := degreeIn_le_length G [e.2] e.1
        have zero : G.degreeIn [] e.2 = 0 := rfl
        simp only [Graph.edgeCountIn,zero,Nat.add_zero]
        exact d
      have empty (u) (hu : u ∈ [e.1,e.2]) : G.degreeIn (vertices rest) u = 0 := by
        apply List.countP_eq_zero.mpr
        intro v hv edge
        obtain ⟨f,hf,hv'⟩ := List.mem_flatMap.mp hv
        exact cross f hf u hu v hv' (of_decide_eq_true edge)
      have noCut := sum_map_le [e.1,e.2] (G.degreeIn (vertices rest)) 0 (fun x hx =>
        Nat.le_of_eq (empty x hx))
      change G.edgeCountIn ([e.1,e.2] ++ vertices rest) ≤ (e :: rest).length
      rw [G.edgeCountIn_append]
      simp only [List.length_cons] at noCut ⊢
      omega
  have totalCut := sum_map_le (vertices ears) (G.degreeIn clique) 2 (fun x hx => by
    obtain ⟨f,hf,inPair⟩ := List.mem_flatMap.mp hx
    rcases (show x = f.1 ∨ x = f.2 by simpa [earInterior] using inPair) with rfl | rfl
    · exact (contacts f hf).1
    · exact (contacts f hf).2)
  have coreCap := edgeCountIn_le_of_c11_free avoid clique nd (by omega)
  rw [ln] at coreCap
  change G.edgeCountIn clique ≤ 28 at coreCap
  have earCap := inside ears separated
  change (List.map (G.degreeIn clique) (vertices ears)).sum ≤ 2 * (ears.flatMap earInterior).length at totalCut
  rw [earInterior_length] at totalCut
  change G.edgeCountIn (vertices ears ++ clique) ≤ _
  rw [G.edgeCountIn_append]
  omega

private def EightCliqueEarFamily.add {G : Graph n} {E : EightCliqueEarCore G}
    (F : EightCliqueEarFamily E) {u v : Fin n} (uo : u ∉ F.core) (vo : v ∉ F.core)
    (u4 : G.Adj u (E.vertex 0)) (v5 : G.Adj v (E.vertex 1)) (edge : G.Adj u v) : EightCliqueEarFamily E := by
  have uv : u ≠ v := fun h => G.loopless v (h ▸ edge)
  refine ⟨(u,v) :: F.ears,?_,?_⟩
  · change (u :: v :: F.core).Nodup
    exact List.nodup_cons.mpr ⟨by simp [uv,uo],List.nodup_cons.mpr ⟨vo,F.distinct⟩⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨u4,v5,edge⟩
    · exact F.valid e he

private theorem EightCliqueEarFamily.exists_maximal {G : Graph n} {E : EightCliqueEarCore G}
    (F : EightCliqueEarFamily E) : ∃ M : EightCliqueEarFamily E,
      F.ears.length ≤ M.ears.length ∧ ∀ N : EightCliqueEarFamily E, N.ears.length ≤ M.ears.length := by
  let p (t : Nat) := ∃ M : EightCliqueEarFamily E, M.ears.length = t
  have bound (t) (hp : p t) : t ≤ n := by
    obtain ⟨M,rfl⟩ := hp
    have le := M.distinct.length_le_of_subset (show M.core ⊆ List.finRange n from fun x _ => List.mem_finRange x)
    change M.core.length ≤ (List.finRange n).length at le
    rw [M.core_length,List.length_finRange] at le
    omega
  obtain ⟨_,⟨M,rfl⟩,maximal⟩ := exists_maximal_nat_of_bound p n ⟨F.ears.length,F,rfl⟩ bound
  exact ⟨M,maximal _ ⟨F,rfl⟩,fun N => maximal _ ⟨N,rfl⟩⟩

private theorem ear_core_budget_of_no_exterior_edge {G : Graph n} (core : List (Fin n)) (nd : core.Nodup)
    (degree : ∀ w ∉ core, G.degreeIn core w ≤ 2)
    (none : ¬ ∃ u v : Fin n, u ∉ core ∧ v ∉ core ∧ G.Adj u v) :
    G.edgeCount ≤ G.edgeCountIn core + 2 * (n - core.length) := by
  obtain ⟨R,rnd,out,_,perm,len⟩ := exterior_list core nd
  have zero : G.edgeCountIn R = 0 := edgeCountIn_zero_of_stable
    (fun u hu v hv uv => none ⟨u,v,out u hu,out v hv,uv⟩)
  have count := sum_map_le R (G.degreeIn core) 2 (fun w hw => degree w (out w hw))
  have e := G.edgeCountIn_perm perm
  rw [G.edgeCountIn_finRange,G.edgeCountIn_append,zero,Nat.zero_add] at e
  omega

private theorem ear_cut_bound {G : Graph n} {core : List (Fin n)}
    (S : G.ShortestAttachmentPath core) (nd : core.Nodup) (long : 4 ≤ S.length)
    (degree : ∀ w ∉ core, G.degreeIn core w ≤ 2) :
    ∃ R : List (Fin n), R.Nodup ∧ R.length + S.length + 1 + core.length = n ∧
      G.edgeCount ≤ G.edgeCountIn core + S.length + 4 + 3 * R.length + G.edgeCountIn R := by
  obtain ⟨R,rnd,len,outer,budget⟩ := whole_edge_budget_with_endpoints S nd long
  have uout : S.start ∉ core := S.path.first ▸ S.exterior ⟨0,Nat.succ_pos _⟩
  have vout : S.finish ∉ core := S.path.last ▸ S.exterior (Fin.last _)
  have l := degree S.start uout
  have r := degree S.finish vout
  have cut := sum_map_le R (fun w => max 3 (G.degreeIn core w)) 3 (fun w hw =>
    Nat.max_le.mpr ⟨by decide,Nat.le_trans (degree w (outer _ hw).1) (by decide)⟩)
  exact ⟨R,rnd,len,by omega⟩

private theorem EightCliqueEarFamily.edge_budget {G : Graph n} {C : EightCliqueEarCore G}
    (F : EightCliqueEarFamily C) (many : 2 ≤ F.ears.length) (avoid : ¬ ContainsC11 G) :
    G.edgeCountIn F.core ≤ 28 + 5 * F.ears.length := by
  apply ear_family_edge_budget avoid C.cliqueVertices (by simp [EightCliqueEarCore.cliqueVertices])
    C.cliqueVertices_nodup
  · obtain ⟨_,hs⟩ := List.pairwise_flatMap.mp (List.nodup_append.mp F.distinct).1
    have withMem : ∀ (L : List (Fin n × Fin n)), L ⊆ F.ears →
      L.Pairwise (fun e f => ∀ u ∈ earInterior e, ∀ v ∈ earInterior f, u ≠ v) →
      L.Pairwise (fun e f => ∀ u ∈ earInterior e, ∀ v ∈ earInterior f, ¬ G.Adj u v) := by
      intro L
      induction L with
      | nil => simp
      | cons e t ih =>
        intro sub rel
        obtain ⟨sep,tail⟩ := List.pairwise_cons.mp rel
        refine List.pairwise_cons.mpr ⟨?_,ih (fun _ h => sub (List.mem_cons_of_mem _ h)) tail⟩
        intro f hf u hu v hv edge
        have distinct : e ≠ f := fun eq =>
          (sep f hf e.1 (by simp [earInterior]) e.1 (by simp [← eq,earInterior])) rfl
        obtain ⟨P,_,p8,p9,p10,p11,_,_⟩ := F.two_ear_subcore (sub (List.mem_cons_self ..))
          (sub (List.mem_cons_of_mem _ hf)) distinct
        rcases (show u = e.1 ∨ u = e.2 by simpa [earInterior] using hu) with rfl | rfl <;>
          rcases (show v = f.1 ∨ v = f.2 by simpa [earInterior] using hv) with rfl | rfl
        · exact P.no_extra_edge avoid 8 10 (by decide) (p8.symm ▸ p10.symm ▸ edge)
        · exact P.no_extra_edge avoid 8 11 (by decide) (p8.symm ▸ p11.symm ▸ edge)
        · exact P.no_extra_edge avoid 9 10 (by decide) (p9.symm ▸ p10.symm ▸ edge)
        · exact P.no_extra_edge avoid 9 11 (by decide) (p9.symm ▸ p11.symm ▸ edge)
    exact withMem F.ears (fun _ h => h) hs
  · intro e he
    obtain ⟨f,hf,ne⟩ := F.other_ear many he
    obtain ⟨P,pl,p8,p9,_,_,_,_⟩ := F.two_ear_subcore he hf ne
    have cap (w : Fin n) (row : ∀ i : Fin 8, 2 ≤ i.val →
        ¬ G.Adj w (C.vertex i.castSucc.castSucc)) : G.degreeIn C.cliqueVertices w ≤ 2 := by
      classical
      let N := C.cliqueVertices.filter (fun z => decide (G.Adj w z))
      have nd : N.Nodup := C.cliqueVertices_nodup.filter _
      have sub : N ⊆ [C.vertex 0,C.vertex 1] := by
        intro z hz
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hz
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
        by_cases large : 2 ≤ i.val
        · exact (row i large (of_decide_eq_true edge)).elim
        · rcases (show i.val = 0 ∨ i.val = 1 by omega) with eq | eq
          · rw [show i = 0 from Fin.ext eq]; exact List.mem_cons_self ..
          · rw [show i = 1 from Fin.ext eq]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      have size := nd.length_le_of_subset sub
      simpa [N,Graph.degreeIn,List.countP_eq_length_filter] using size
    constructor
    · apply cap
      intro i large edge
      let j : Fin 12 := ⟨i.val,by have := i.isLt; omega⟩
      have bad : 2 ≤ j.val ∧ j.val < 8 ∧ 8 ≤ (8 : Fin 12).val := ⟨large,i.isLt,by decide⟩
      exact P.no_extra_edge avoid j 8 (Or.inl bad) ((pl i).symm ▸ p8.symm ▸ G.symmetric edge)
    · apply cap
      intro i large edge
      let j : Fin 12 := ⟨i.val,by have := i.isLt; omega⟩
      have bad : 2 ≤ j.val ∧ j.val < 8 ∧ 8 ≤ (9 : Fin 12).val := ⟨large,i.isLt,by decide⟩
      exact P.no_extra_edge avoid j 9 (Or.inl bad) ((pl i).symm ▸ p9.symm ▸ G.symmetric edge)

private theorem EightCliqueEarFamily.shortest_length {G : Graph n} {C : EightCliqueEarCore G}
    (F : EightCliqueEarFamily C) (many : 2 ≤ F.ears.length) (avoid : ¬ ContainsC11 G)
    (maximal : ∀ N : EightCliqueEarFamily C, N.ears.length ≤ F.ears.length)
    (S : G.ShortestAttachmentPath F.core) : 6 ≤ S.length := by
  apply Classical.byContradiction
  intro tooShort
  have short : S.length < 6 := by omega
  obtain ⟨P,i,j,ir,jl,p0,p1,sub⟩ := F.subcore_covering_pair many S.right_mem S.left_mem
  have ne : i ≠ j := fun h => S.labels_distinct (jl.symm.trans (h ▸ ir))
  by_cases permitted : S.length = 1 ∧ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0))
  · have edge := ends_adjacent_of_shortest_path_one S permitted.1
    have first : S.path.vertex (0 : Fin (S.length+1)) = S.start := S.path.first
    have uo : S.start ∉ F.core := first ▸ S.exterior 0
    have vo : S.finish ∉ F.core := S.path.last ▸ S.exterior (Fin.last _)
    rcases permitted.2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have bad := maximal (F.add vo uo ((ir.symm.trans p0) ▸ S.right_edge)
        ((jl.symm.trans p1) ▸ S.left_edge) (G.symmetric edge))
      change F.ears.length+1 ≤ F.ears.length at bad
      omega
    · have bad := maximal (F.add uo vo ((jl.symm.trans p0) ▸ S.left_edge)
        ((ir.symm.trans p1) ▸ S.right_edge) edge)
      change F.ears.length+1 ≤ F.ears.length at bad
      omega
  have compatible : S.length ≠ 1 ∨ ¬ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) := by
    by_cases one : S.length = 1
    · exact Or.inr fun h => permitted ⟨one,h⟩
    · exact Or.inl one
  obtain ⟨Q,qin⟩ := P.path (twoEar_short_path_check ⟨S.length,short⟩ i j S.positive ne compatible)
  have route : ∃ Q : G.SimplePath (9 - S.length) S.right S.left, ∀ t, Q.vertex t ∈ F.core :=
    ⟨Q.reframe ir jl,fun t => sub (qin t)⟩
  exact avoid (containsC11_of_exterior_and_interior_paths F.distinct S.left_mem S.right_mem
    S.labels_distinct S.path S.exterior (G.symmetric S.left_edge) S.right_edge route (by omega) (by omega))

private theorem EightCliqueEarCore.two_ear_family {G : Graph n} (C : EightCliqueEarCore G)
    (two : C.HasSecondEar) : ∃ F : EightCliqueEarFamily C, 2 ≤ F.ears.length := by
  obtain ⟨u,v,uo,vo,au,uv,vb⟩ := two
  let empty : EightCliqueEarFamily C := ⟨[],C.cliqueVertices_nodup,by simp⟩
  have outside (j : Fin 10) (large : 8 ≤ j.val) : C.vertex j ∉ empty.core := by
    intro h
    obtain ⟨i,_,eq⟩ := List.mem_map.mp (show C.vertex j ∈ C.cliqueVertices from h)
    have values := congrArg Fin.val (C.injective eq)
    change i.val = j.val at values
    have := i.isLt
    omega
  let first := empty.add (outside 8 (by decide)) (outside 9 (by decide))
    (C.edges 8 0 (by decide)) (C.edges 9 1 (by decide)) (C.edges 8 9 (by decide))
  have covered : first.core ⊆ C.labels := by
    intro x hx
    change x ∈ C.vertex 8 :: C.vertex 9 :: C.cliqueVertices at hx
    rcases List.mem_cons.mp hx with rfl | rest
    · exact C.labels_mem 8
    rcases List.mem_cons.mp rest with rfl | clique
    · exact C.labels_mem 9
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp clique
    exact C.labels_mem i.castSucc.castSucc
  have fresh (w : Fin n) (f : ∀ i, w ≠ C.vertex i) : w ∉ first.core := by
    intro h
    obtain ⟨i,_,e⟩ := List.mem_map.mp (covered h)
    exact f i e.symm
  refine ⟨first.add (fresh u uo) (fresh v vo) (G.symmetric au) vb uv,?_⟩
  change 2 ≤ 2
  exact Nat.le_refl _

set_option maxRecDepth 12000 in
private theorem multi_ear_table : ∀ (b : Fin 42) (t : Fin 17) (d : Fin 42),
    31 ≤ b.val → 2 ≤ t.val → 6 ≤ d.val → 8 + 2*t.val + d.val + 1 ≤ b.val →
    let r := b.val - (8 + 2*t.val + d.val + 1)
    28 + 5*t.val + d.val + 4 + 3*r + cycleFreeEdgeBound r < requiredBlockEdges b.val := by
  decide +kernel

/-- The two-ear obstruction is impossible throughout the dense-block
range. A maximum family costs at most five edges per ear, and every
remaining exterior path with distinct contacts has length at least six. -/
theorem no_two_same_pair_ears_of_dense_block {G : Graph n} (lo : 31 ≤ n) (hi : n ≤ 41)
    (conn : G.IsTwoConnected) (avoid : ¬ ContainsC11 G) (dense : requiredBlockEdges n ≤ G.edgeCount) :
    ¬ ∃ C : EightCliqueEarCore G, C.HasSecondEar := by
  rintro ⟨C,two⟩
  obtain ⟨F,many⟩ := C.two_ear_family two
  obtain ⟨M,le,maximal⟩ := F.exists_maximal
  have manyM : 2 ≤ M.ears.length := by omega
  have dc (w : Fin n) (h : w ∉ M.core) : G.degreeIn M.core w ≤ 2 :=
    M.degree_le_two manyM avoid h
  have eCore := M.edge_budget manyM avoid
  have sz := M.core_length
  have size := M.distinct.length_le_of_subset (show M.core ⊆ List.finRange n from fun w _ => List.mem_finRange w)
  change M.core.length ≤ (List.finRange n).length at size
  rw [List.length_finRange] at size
  let t : Fin 17 := ⟨M.ears.length,by omega⟩
  by_cases edges : ∃ u v : Fin n, u ∉ M.core ∧ v ∉ M.core ∧ G.Adj u v
  · obtain ⟨u,v,uo,vo,uv⟩ := edges
    have sub : C.cliqueVertices ⊆ M.core := fun _ h => List.mem_append_right _ h
    obtain ⟨S⟩ := G.exists_shortest_attachment_path M.core conn
      (sub (C.mem_cliqueVertices 0)) (sub (C.mem_cliqueVertices 1))
      (fun eq => (by decide : (0 : Fin 10) ≠ 1) (C.injective eq)) uo vo uv
    have long := M.shortest_length manyM avoid maximal S
    obtain ⟨R,nd,len,budget⟩ := ear_cut_bound S M.distinct (by omega) dc
    have eR := edgeCountIn_le_of_c11_free avoid R nd (by omega)
    have room : 8 + 2*M.ears.length + S.length + 1 ≤ n := by omega
    have limit := multi_ear_table ⟨n,by omega⟩ t ⟨S.length,by omega⟩ lo manyM long room
    change 28 + 5*M.ears.length + S.length + 4 + 3*(n-(8+2*M.ears.length+S.length+1)) +
      cycleFreeEdgeBound (n-(8+2*M.ears.length+S.length+1)) < requiredBlockEdges n at limit
    rw [show n-(8+2*M.ears.length+S.length+1) = R.length by omega] at limit
    omega
  · have bound := ear_core_budget_of_no_exterior_edge M.core M.distinct dc edges
    have table : ∀ (b : Fin 42) (t : Fin 17), 31 ≤ b.val → 8+2*t.val ≤ b.val →
        28 + 5*t.val + 2*(b.val-(8+2*t.val)) < requiredBlockEdges b.val := by decide +kernel
    have room : 8+2*M.ears.length ≤ n := by omega
    have strict := table ⟨n,by omega⟩ t lo room
    change 28 + 5*M.ears.length + 2*(n-(8+2*M.ears.length)) < requiredBlockEdges n at strict
    rw [← sz] at strict
    omega

/-- No dense two-connected block of candidate order contains an eight-clique. -/
theorem no_eightClique_of_dense_block {G : Graph n} (lo : 31 ≤ n) (hi : n ≤ 41)
    (conn : G.IsTwoConnected) (avoid : ¬ ContainsC11 G) (dense : requiredBlockEdges n ≤ G.edgeCount) :
    ¬ G.ContainsClique 8 := fun clique =>
  no_two_same_pair_ears_of_dense_block lo hi conn avoid dense
    (two_same_pair_ears_of_dense_eightClique lo hi conn avoid dense clique)

end RamseyC11
end
