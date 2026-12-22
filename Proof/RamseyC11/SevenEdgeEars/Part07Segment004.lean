module
import all RamseyC11.TriangleSevenEarLifts
import Lean
import all RamseyC11.SevenEdgeEars.Part04
import all RamseyC11.SevenEdgeEars.Part05
import all RamseyC11.SevenEdgeEars.Part06
import all RamseyC11.SevenEdgeEars.Part01
import all RamseyC11.SevenEdgeEars.Part02
import all RamseyC11.SevenEdgeEars.Part03

import all RamseyC11.SevenEdgeEars.Part07Segment003


section
namespace RamseyC11.CliqueProfiles.SevenBitmap

open RamseyC9 K6EarCores SixEarExtension RamseyC11.CliqueProfiles.Ear3Length7

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 8192

def row340 : ShortRow := ⟨35635878431, [8], true, [4994226144001, 5287428391696, 5854288577282, 7923959497536, 7924462814080, 8053311832836], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank340 : Array TriangleSevenLiftSeed := #[liftSeeds9[0]'(by decide), liftSeeds33[19]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked340 : row340.checked bank340 = true := by decide +kernel

def row341 : ShortRow := ⟨35635878447, [8], true, [5287428391696, 5854288577282, 7193249399553, 7923959497536, 7924462814080, 8053311832836], [], [(256, 0), (264, 0), (288, 1), (296, 1)]⟩
def bank341 : Array TriangleSevenLiftSeed := #[liftSeeds9[0]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked341 : row341.checked bank341 = true := by decide +kernel

def row342 : ShortRow := ⟨35635878455, [8], true, [4994226144001, 7193249400066, 7486451647760, 7923959498048, 7924462814592, 8053311833348], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank342 : Array TriangleSevenLiftSeed := #[liftSeeds25[29]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked342 : row342.checked bank342 = true := by decide +kernel

def row343 : ShortRow := ⟨35635878551, [8], true, [4994226144001, 7486451524872, 7486451647760, 7923959498048, 7924462814592, 8053311833348], [], [(256, 0), (258, 1), (288, 2), (290, 3)]⟩
def bank343 : Array TriangleSevenLiftSeed := #[liftSeeds25[29]'(by decide), liftSeeds9[6]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked343 : row343.checked bank343 = true := by decide +kernel

def row344 : ShortRow := ⟨35636003351, [3], true, [7906710340105, 7906710340618, 7906711077912, 7633042572576, 7908356687040, 8053311833348, 7906846737504, 7923959498048, 7924462814592], [], [(8, 0), (12, 1), (40, 2), (44, 3), (72, 4), (76, 5), (136, 6), (140, 6), (168, 6), (172, 6), (264, 7)]⟩
def bank344 : Array TriangleSevenLiftSeed := #[liftSeeds1[9]'(by decide), liftSeeds1[19]'(by decide), liftSeeds5[2]'(by decide), liftSeeds31[29]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide), liftSeeds32[13]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked344 : row344.checked bank344 = true := by decide +kernel

def row345 : ShortRow := ⟨35636007447, [3], true, [7906710340105, 7906710340618, 7906711077912, 7633042572576, 7908356687040, 8053311833348, 7906846737504, 7923959498048, 7924462814592], [], [(8, 0), (12, 1), (40, 2), (44, 3), (72, 4), (76, 5), (136, 6), (140, 6), (168, 6), (172, 6), (264, 7)]⟩
def bank345 : Array TriangleSevenLiftSeed := #[liftSeeds1[9]'(by decide), liftSeeds1[16]'(by decide), liftSeeds5[2]'(by decide), liftSeeds31[29]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide), liftSeeds32[13]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked345 : row345.checked bank345 = true := by decide +kernel

def row346 : ShortRow := ⟨35640066583, [0, 3, 4, 6, 8], false, [4994226144001, 7906217591888, 7906710340618, 7906720908336, 7906846737504, 7924462814592, 7906710340105, 8053311833348, 7908356687040, 7906711077912, 7922248516872, 7923959498048], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (18, 4), (19, 5), (20, 6), (21, 7), (22, 8), (33, 9), (35, 9), (37, 9), (40, 10), (44, 11), (65, 12), (66, 13), (67, 12), (68, 14), (69, 12), (70, 14), (72, 15), (76, 14), (129, 16), (131, 17), (133, 18), (136, 19), (140, 19), (144, 20), (145, 20), (146, 20), (147, 20), (148, 20), (149, 20), (150, 20), (161, 9), (163, 9), (165, 9), (168, 19), (172, 19), (258, 21), (272, 22), (274, 22), (288, 23), (290, 24)]⟩
def bank346 : Array TriangleSevenLiftSeed := #[liftSeeds1[3]'(by decide), liftSeeds1[6]'(by decide), liftSeeds1[26]'(by decide), liftSeeds2[24]'(by decide), liftSeeds3[7]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[22]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds5[3]'(by decide), liftSeeds31[29]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[25]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds7[6]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds9[15]'(by decide), liftSeeds32[30]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked346 : row346.checked bank346 = true := by decide +kernel

def row347 : ShortRow := ⟨35640066711, [0], true, [4994226144001, 7906710340105, 7906217591888, 7906720908336, 7906846737504, 7908356687040], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 4), (21, 5), (33, 6), (35, 6), (37, 6), (65, 7), (67, 7), (69, 7), (129, 8), (131, 9), (133, 10), (145, 11), (147, 11), (149, 11), (161, 6), (163, 6), (165, 6)]⟩
def bank347 : Array TriangleSevenLiftSeed := #[liftSeeds0[21]'(by decide), liftSeeds1[3]'(by decide), liftSeeds1[6]'(by decide), liftSeeds2[24]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[27]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked347 : row347.checked bank347 = true := by decide +kernel

def row348 : ShortRow := ⟨35640067607, [8], true, [4994226144001, 4996440441616, 7922248516872, 7923959498048, 7924462814592, 8053311833348], [], [(256, 0), (258, 0), (288, 1), (290, 2)]⟩
def bank348 : Array TriangleSevenLiftSeed := #[liftSeeds25[27]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked348 : row348.checked bank348 = true := by decide +kernel

def row349 : ShortRow := ⟨35640068631, [0], true, [4994226144001, 7906710340105, 7906217591888, 7906720908336, 7906846737504, 7908356687040], [519, 674], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 4), (21, 5), (33, 6), (35, 6), (37, 6), (65, 7), (67, 7), (69, 7), (129, 8), (131, 9), (133, 10), (145, 11), (147, 11), (149, 11), (161, 6), (165, 6)]⟩
def bank349 : Array TriangleSevenLiftSeed := #[liftSeeds0[22]'(by decide), liftSeeds1[3]'(by decide), liftSeeds1[6]'(by decide), liftSeeds2[13]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[29]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked349 : row349.checked bank349 = true := by decide +kernel

def row350 : ShortRow := ⟨35640069655, [8], true, [4994226144001, 4996440441616, 7922248516872, 7923959498048, 7924462814592, 8053311833348], [], [(256, 0), (258, 1), (288, 2), (290, 3)]⟩
def bank350 : Array TriangleSevenLiftSeed := #[liftSeeds25[27]'(by decide), liftSeeds9[6]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked350 : row350.checked bank350 = true := by decide +kernel

def row351 : ShortRow := ⟨35640070679, [0, 3, 4, 6, 8], false, [4994226144001, 7906217591888, 7906710340618, 7906720908336, 7906846737504, 7924462814592, 7906710340105, 8053311833348, 7908356687040, 7906711077912, 7922248516872, 7486451647760, 7923959498048], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (18, 4), (19, 5), (20, 6), (21, 7), (22, 8), (33, 9), (35, 9), (37, 9), (40, 10), (44, 11), (65, 12), (66, 13), (67, 12), (68, 14), (69, 12), (70, 14), (72, 15), (76, 14), (129, 16), (131, 17), (133, 18), (136, 19), (140, 19), (144, 20), (145, 20), (146, 20), (147, 20), (148, 20), (149, 20), (150, 20), (161, 9), (163, 9), (165, 9), (168, 19), (172, 19), (258, 21), (288, 22), (290, 23)]⟩
def bank351 : Array TriangleSevenLiftSeed := #[liftSeeds1[3]'(by decide), liftSeeds1[6]'(by decide), liftSeeds1[16]'(by decide), liftSeeds2[14]'(by decide), liftSeeds19[15]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[22]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds5[3]'(by decide), liftSeeds31[29]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[20]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[30]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds9[7]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked351 : row351.checked bank351 = true := by decide +kernel

def row352 : ShortRow := ⟨35640071703, [8], true, [4994226144001, 4996440441616, 7922248516872, 7923959498048, 7924462814592, 8053311833348], [], [(256, 0), (258, 1), (288, 2), (290, 3)]⟩
def bank352 : Array TriangleSevenLiftSeed := #[liftSeeds25[27]'(by decide), liftSeeds9[7]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked352 : row352.checked bank352 = true := by decide +kernel

def row353 : ShortRow := ⟨35640072727, [8], true, [4994226144001, 7486451647760, 7922248516872, 7923959498048, 7924462814592, 8053311833348], [], [(256, 0), (258, 1), (288, 2), (290, 3)]⟩
def bank353 : Array TriangleSevenLiftSeed := #[liftSeeds25[29]'(by decide), liftSeeds9[6]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked353 : row353.checked bank353 = true := by decide +kernel

def row354 : ShortRow := ⟨35644260887, [0], true, [4994226144001, 7906710340105, 7906217591888, 7906720908336, 7906846737504, 7908356687040], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 3), (21, 3), (33, 4), (35, 4), (37, 4), (65, 5), (67, 5), (69, 5), (129, 6), (131, 7), (133, 8), (145, 9), (147, 9), (149, 9), (161, 4), (163, 4), (165, 4)]⟩
def bank354 : Array TriangleSevenLiftSeed := #[liftSeeds0[23]'(by decide), liftSeeds1[3]'(by decide), liftSeeds1[6]'(by decide), liftSeeds2[21]'(by decide), liftSeeds0[1]'(by decide), liftSeeds0[3]'(by decide), liftSeeds7[6]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked354 : row354.checked bank354 = true := by decide +kernel

def row355 : ShortRow := ⟨35644260895, [0], true, [4994226144001, 7906710340105, 7906217591376, 7906720907824, 7906846736992, 7908356686528], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 3), (21, 3), (33, 4), (35, 4), (37, 4), (65, 5), (67, 5), (69, 5), (129, 6), (131, 7), (133, 8), (145, 9), (147, 9), (149, 9), (161, 4), (163, 4), (165, 4)]⟩
def bank355 : Array TriangleSevenLiftSeed := #[liftSeeds0[23]'(by decide), liftSeeds1[3]'(by decide), liftSeeds1[6]'(by decide), liftSeeds2[21]'(by decide), liftSeeds0[1]'(by decide), liftSeeds0[3]'(by decide), liftSeeds7[6]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked355 : row355.checked bank355 = true := by decide +kernel

def row356 : ShortRow := ⟨35644260919, [0], true, [4994226144001, 7906710340105, 7906217591888, 7906720908336, 7906846737504, 7908356687040], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 3), (21, 3), (33, 4), (35, 4), (37, 4), (65, 5), (67, 5), (69, 5), (129, 6), (131, 7), (133, 8), (145, 9), (147, 9), (149, 9), (161, 4), (163, 4), (165, 4)]⟩
def bank356 : Array TriangleSevenLiftSeed := #[liftSeeds0[23]'(by decide), liftSeeds1[3]'(by decide), liftSeeds1[6]'(by decide), liftSeeds2[21]'(by decide), liftSeeds0[1]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[26]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked356 : row356.checked bank356 = true := by decide +kernel

def row357 : ShortRow := ⟨35644261015, [0], true, [4994226144001, 7906710340105, 7906217591888, 7906720908336, 7906846737504, 7908356687040], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 3), (21, 3), (33, 4), (35, 4), (37, 4), (65, 5), (67, 5), (69, 5), (129, 6), (131, 7), (133, 8), (145, 9), (147, 9), (149, 9), (161, 4), (163, 4), (165, 4)]⟩
def bank357 : Array TriangleSevenLiftSeed := #[liftSeeds0[23]'(by decide), liftSeeds1[3]'(by decide), liftSeeds1[6]'(by decide), liftSeeds2[21]'(by decide), liftSeeds0[1]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[27]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked357 : row357.checked bank357 = true := by decide +kernel

def row358 : ShortRow := ⟨35644262927, [8], true, [5287428391696, 5854288577282, 7779507667776, 7924462814080, 8053311832836, 7906710340105], [], [(256, 0), (257, 0), (264, 0), (288, 1), (289, 2), (296, 1)]⟩
def bank358 : Array TriangleSevenLiftSeed := #[liftSeeds9[0]'(by decide), liftSeeds9[22]'(by decide), liftSeeds21[27]'(by decide)]
theorem checked358 : row358.checked bank358 = true := by decide +kernel

def row359 : ShortRow := ⟨35644262935, [0], true, [4994226144001, 7906710340105, 7906217591888, 7906720908336, 7906846737504, 7908356687040], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 3), (21, 3), (33, 4), (35, 4), (37, 4), (65, 5), (67, 5), (69, 5), (129, 6), (131, 7), (133, 8), (145, 9), (147, 9), (149, 9), (161, 4), (163, 4), (165, 4)]⟩
def bank359 : Array TriangleSevenLiftSeed := #[liftSeeds0[23]'(by decide), liftSeeds1[3]'(by decide), liftSeeds1[6]'(by decide), liftSeeds2[21]'(by decide), liftSeeds0[1]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[29]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked359 : row359.checked bank359 = true := by decide +kernel

def row360 : ShortRow := ⟨35644262943, [8], true, [4994226144001, 5287428391696, 5854288577282, 7779507667776, 7924462814080, 8053311832836], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank360 : Array TriangleSevenLiftSeed := #[liftSeeds9[0]'(by decide), liftSeeds33[19]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked360 : row360.checked bank360 = true := by decide +kernel

def row361 : ShortRow := ⟨35644262959, [8], true, [5287428391696, 5854288577282, 7193249399553, 7779507667776, 7924462814080, 8053311832836], [], [(256, 0), (264, 0), (288, 1), (296, 1)]⟩
def bank361 : Array TriangleSevenLiftSeed := #[liftSeeds9[0]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked361 : row361.checked bank361 = true := by decide +kernel

def row362 : ShortRow := ⟨35644262967, [8], true, [4994226144001, 7193249400066, 7195463697680, 7779507668288, 7924462814592, 8053311833348], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank362 : Array TriangleSevenLiftSeed := #[liftSeeds25[26]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked362 : row362.checked bank362 = true := by decide +kernel

def row363 : ShortRow := ⟨35644263063, [3], true, [7906217469000, 7906710340105, 7906710340618, 7906711077912, 7906720785448, 7924462814592, 8053311833348], [], [(8, 0), (12, 1), (136, 2), (140, 2), (264, 3)]⟩
def bank363 : Array TriangleSevenLiftSeed := #[liftSeeds30[10]'(by decide), liftSeeds1[23]'(by decide), liftSeeds32[13]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked363 : row363.checked bank363 = true := by decide +kernel

def row364 : ShortRow := ⟨35644263959, [8], true, [4994226144001, 4996440441616, 7779507668288, 7924462814592, 8053311833348, 7906710340618], [], [(256, 0), (258, 1), (264, 2), (288, 3), (290, 4), (296, 2)]⟩
def bank364 : Array TriangleSevenLiftSeed := #[liftSeeds25[27]'(by decide), liftSeeds9[6]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked364 : row364.checked bank364 = true := by decide +kernel

def row365 : ShortRow := ⟨35644263967, [8], true, [4994226144001, 5287428391696, 5854288577282, 7779507667776, 7924462814080, 8053311832836], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank365 : Array TriangleSevenLiftSeed := #[liftSeeds9[0]'(by decide), liftSeeds33[19]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked365 : row365.checked bank365 = true := by decide +kernel

def row366 : ShortRow := ⟨35644263991, [8], true, [4994226144001, 4996440441616, 7193249400066, 7779507668288, 7924462814592, 8053311833348], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank366 : Array TriangleSevenLiftSeed := #[liftSeeds25[27]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked366 : row366.checked bank366 = true := by decide +kernel

def row367 : ShortRow := ⟨35644264983, [0], true, [4994226144001, 7906710340105, 7906217591888, 7906720908336, 7906846737504, 7908356687040], [519, 676], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 3), (21, 3), (33, 4), (35, 4), (37, 4), (65, 5), (67, 5), (69, 5), (129, 6), (131, 7), (133, 8), (145, 9), (147, 9), (149, 9), (161, 4), (163, 4)]⟩
def bank367 : Array TriangleSevenLiftSeed := #[liftSeeds0[23]'(by decide), liftSeeds1[3]'(by decide), liftSeeds1[6]'(by decide), liftSeeds2[21]'(by decide), liftSeeds0[1]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[30]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked367 : row367.checked bank367 = true := by decide +kernel

def row368 : ShortRow := ⟨35644264991, [3], true, [7906710340105, 7906710340618, 7906711077400, 7779507667776, 7906846736992, 7924462814080, 7908356686528, 8053311832836], [676], [(8, 0), (12, 1), (40, 2), (44, 2), (72, 3), (76, 4), (136, 5), (140, 5), (168, 5), (264, 6), (296, 6)]⟩
def bank368 : Array TriangleSevenLiftSeed := #[liftSeeds30[11]'(by decide), liftSeeds1[23]'(by decide), liftSeeds5[4]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide), liftSeeds32[13]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked368 : row368.checked bank368 = true := by decide +kernel

def row369 : ShortRow := ⟨35644265015, [3], true, [7906710340105, 7906710340618, 7906711077912, 7779507668288, 7906846737504, 7924462814592, 7908356687040, 8053311833348], [676], [(8, 0), (12, 1), (40, 2), (44, 2), (72, 3), (76, 4), (136, 5), (140, 5), (168, 5), (264, 6), (296, 6)]⟩
def bank369 : Array TriangleSevenLiftSeed := #[liftSeeds30[12]'(by decide), liftSeeds1[23]'(by decide), liftSeeds5[4]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide), liftSeeds32[13]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked369 : row369.checked bank369 = true := by decide +kernel

def row370 : ShortRow := ⟨35644267023, [8], true, [5287428391696, 5854288577282, 7779507667776, 7924462814080, 8053311832836, 7906710340105], [], [(256, 0), (257, 0), (264, 0), (288, 1), (289, 2), (296, 1)]⟩
def bank370 : Array TriangleSevenLiftSeed := #[liftSeeds9[0]'(by decide), liftSeeds9[22]'(by decide), liftSeeds21[27]'(by decide)]
theorem checked370 : row370.checked bank370 = true := by decide +kernel

def row371 : ShortRow := ⟨35644267031, [8], true, [4994226144001, 7486451647760, 7779507668288, 7924462814592, 8053311833348, 7906710340618], [], [(256, 0), (258, 1), (264, 2), (288, 3), (290, 4), (296, 2)]⟩
def bank371 : Array TriangleSevenLiftSeed := #[liftSeeds25[29]'(by decide), liftSeeds9[6]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked371 : row371.checked bank371 = true := by decide +kernel

def row372 : ShortRow := ⟨35644267039, [8], true, [4994226144001, 5287428391696, 5854288577282, 7779507667776, 7924462814080, 8053311832836], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank372 : Array TriangleSevenLiftSeed := #[liftSeeds9[0]'(by decide), liftSeeds33[19]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked372 : row372.checked bank372 = true := by decide +kernel

def row373 : ShortRow := ⟨35644267055, [8], true, [5287428391696, 5854288577282, 7193249399553, 7779507667776, 7924462814080, 8053311832836], [], [(256, 0), (264, 0), (288, 1), (296, 1)]⟩
def bank373 : Array TriangleSevenLiftSeed := #[liftSeeds9[0]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked373 : row373.checked bank373 = true := by decide +kernel

def row374 : ShortRow := ⟨35644267063, [8], true, [4994226144001, 7193249400066, 7486451647760, 7779507668288, 7924462814592, 8053311833348], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank374 : Array TriangleSevenLiftSeed := #[liftSeeds25[29]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked374 : row374.checked bank374 = true := by decide +kernel

def row375 : ShortRow := ⟨35644391959, [3], true, [7906710340105, 7906710340618, 7906711077912, 7633042572576, 7908356687040, 8053311833348, 7906846737504, 7779507668288, 7924462814592], [], [(8, 0), (12, 1), (40, 2), (44, 2), (72, 3), (76, 4), (136, 5), (140, 5), (168, 5), (172, 5), (264, 6)]⟩
def bank375 : Array TriangleSevenLiftSeed := #[liftSeeds1[9]'(by decide), liftSeeds1[23]'(by decide), liftSeeds5[4]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide), liftSeeds32[13]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked375 : row375.checked bank375 = true := by decide +kernel

def row376 : ShortRow := ⟨35652649495, [8], true, [4994226144001, 7922821137680, 7923959498048, 7924462814592, 8053311833348, 7906710340618], [], [(256, 0), (258, 1), (264, 2), (288, 3), (290, 4), (296, 2)]⟩
def bank376 : Array TriangleSevenLiftSeed := #[liftSeeds9[1]'(by decide), liftSeeds9[15]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked376 : row376.checked bank376 = true := by decide +kernel

def row377 : ShortRow := ⟨35652649503, [4], true, [7906217591376, 7906711077400, 7906720907824, 7922821137168], [519], [(16, 0), (17, 1), (18, 2), (19, 3), (20, 4), (21, 5), (22, 6), (144, 7), (145, 7), (146, 7), (147, 7), (148, 7), (149, 7), (150, 7)]⟩
def bank377 : Array TriangleSevenLiftSeed := #[liftSeeds18[19]'(by decide), liftSeeds2[22]'(by decide), liftSeeds3[5]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[23]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked377 : row377.checked bank377 = true := by decide +kernel

def row378 : ShortRow := ⟨35652649527, [4], true, [7906217591888, 7906711077912, 7906720908336, 7922821137680], [519], [(16, 0), (17, 1), (18, 2), (19, 3), (20, 4), (21, 5), (22, 6), (144, 7), (145, 7), (146, 7), (147, 7), (148, 7), (149, 7), (150, 7)]⟩
def bank378 : Array TriangleSevenLiftSeed := #[liftSeeds18[19]'(by decide), liftSeeds2[22]'(by decide), liftSeeds3[5]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[23]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked378 : row378.checked bank378 = true := by decide +kernel

def row379 : ShortRow := ⟨35652651535, [8], true, [5287428391696, 5854288577282, 7923959497536, 7924462814080, 8053311832836, 7906710340105], [], [(256, 0), (257, 0), (264, 0), (288, 1), (289, 2), (296, 1)]⟩
def bank379 : Array TriangleSevenLiftSeed := #[liftSeeds9[0]'(by decide), liftSeeds9[22]'(by decide), liftSeeds21[27]'(by decide)]
theorem checked379 : row379.checked bank379 = true := by decide +kernel

def row380 : ShortRow := ⟨35652651543, [8], true, [4994226144001, 7922821137680, 7923959498048, 7924462814592, 8053311833348, 7906710340618], [], [(256, 0), (258, 1), (264, 2), (288, 3), (290, 4), (296, 2)]⟩
def bank380 : Array TriangleSevenLiftSeed := #[liftSeeds8[31]'(by decide), liftSeeds9[6]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked380 : row380.checked bank380 = true := by decide +kernel

def row381 : ShortRow := ⟨35652651551, [8], true, [4994226144001, 5287428391696, 5854288577282, 7923959497536, 7924462814080, 8053311832836], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank381 : Array TriangleSevenLiftSeed := #[liftSeeds9[0]'(by decide), liftSeeds33[19]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked381 : row381.checked bank381 = true := by decide +kernel

def row382 : ShortRow := ⟨35652651567, [8], true, [5287428391696, 5854288577282, 7193249399553, 7923959497536, 7924462814080, 8053311832836], [], [(256, 0), (264, 0), (288, 1), (296, 1)]⟩
def bank382 : Array TriangleSevenLiftSeed := #[liftSeeds9[0]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked382 : row382.checked bank382 = true := by decide +kernel

def row383 : ShortRow := ⟨35652651575, [8], true, [4994226144001, 7193249400066, 7922821137680, 7923959498048, 7924462814592, 8053311833348], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank383 : Array TriangleSevenLiftSeed := #[liftSeeds8[31]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked383 : row383.checked bank383 = true := by decide +kernel

def row384 : ShortRow := ⟨35652652567, [8], true, [4994226144001, 7922756010768, 7923955319616, 7924462814592, 8053311833348, 7906710340618], [], [(256, 0), (258, 1), (264, 2), (288, 3), (290, 4), (296, 2)]⟩
def bank384 : Array TriangleSevenLiftSeed := #[liftSeeds8[31]'(by decide), liftSeeds9[6]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked384 : row384.checked bank384 = true := by decide +kernel

def row385 : ShortRow := ⟨35652652575, [8], true, [4994226144001, 5287428391696, 5854288577282, 7923959497536, 7924462814080, 8053311832836], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank385 : Array TriangleSevenLiftSeed := #[liftSeeds9[0]'(by decide), liftSeeds33[19]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked385 : row385.checked bank385 = true := by decide +kernel

def row386 : ShortRow := ⟨35652652599, [8], true, [4994226144001, 7193249400066, 7922756010768, 7923955319616, 7924462814592, 8053311833348], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank386 : Array TriangleSevenLiftSeed := #[liftSeeds8[31]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked386 : row386.checked bank386 = true := by decide +kernel

def row387 : ShortRow := ⟨35652653591, [8], true, [4994226144001, 7486451647760, 7923959498048, 7924462814592, 8053311833348, 7906710340618], [], [(256, 0), (258, 1), (264, 2), (288, 3), (290, 4), (296, 2)]⟩
def bank387 : Array TriangleSevenLiftSeed := #[liftSeeds25[30]'(by decide), liftSeeds9[7]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked387 : row387.checked bank387 = true := by decide +kernel

def row388 : ShortRow := ⟨35652653599, [8], true, [4994226144001, 5854288577282, 7486451647248, 7923959497536, 7924462814080, 8053311832836], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank388 : Array TriangleSevenLiftSeed := #[liftSeeds25[30]'(by decide), liftSeeds33[19]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked388 : row388.checked bank388 = true := by decide +kernel

def row389 : ShortRow := ⟨35652653623, [8], true, [4994226144001, 7193249400066, 7486451647760, 7923959498048, 7924462814592, 8053311833348], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank389 : Array TriangleSevenLiftSeed := #[liftSeeds25[30]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked389 : row389.checked bank389 = true := by decide +kernel

def row390 : ShortRow := ⟨35652655631, [8], true, [5287428391696, 5854288577282, 7923959497536, 7924462814080, 8053311832836, 7906710340105], [], [(256, 0), (257, 0), (264, 0), (288, 1), (289, 2), (296, 1)]⟩
def bank390 : Array TriangleSevenLiftSeed := #[liftSeeds9[0]'(by decide), liftSeeds9[22]'(by decide), liftSeeds21[27]'(by decide)]
theorem checked390 : row390.checked bank390 = true := by decide +kernel

def row391 : ShortRow := ⟨35652655639, [8], true, [4994226144001, 7486451647760, 7923959498048, 7924462814592, 8053311833348, 7906710340618], [], [(256, 0), (258, 1), (264, 2), (288, 3), (290, 4), (296, 2)]⟩
def bank391 : Array TriangleSevenLiftSeed := #[liftSeeds8[31]'(by decide), liftSeeds9[6]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked391 : row391.checked bank391 = true := by decide +kernel

def row392 : ShortRow := ⟨35652655647, [8], true, [4994226144001, 5287428391696, 5854288577282, 7923959497536, 7924462814080, 8053311832836], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank392 : Array TriangleSevenLiftSeed := #[liftSeeds9[0]'(by decide), liftSeeds33[19]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked392 : row392.checked bank392 = true := by decide +kernel

def row393 : ShortRow := ⟨35652655663, [8], true, [5287428391696, 5854288577282, 7193249399553, 7923959497536, 7924462814080, 8053311832836], [], [(256, 0), (264, 0), (288, 1), (296, 1)]⟩
def bank393 : Array TriangleSevenLiftSeed := #[liftSeeds9[0]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked393 : row393.checked bank393 = true := by decide +kernel

def row394 : ShortRow := ⟨35652655671, [8], true, [4994226144001, 7193249400066, 7486451647760, 7923959498048, 7924462814592, 8053311833348], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank394 : Array TriangleSevenLiftSeed := #[liftSeeds8[31]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked394 : row394.checked bank394 = true := by decide +kernel

def row395 : ShortRow := ⟨35661038103, [4], true, [7906217591888, 7906711077912, 7906720908336, 7922821137680], [519], [(16, 0), (17, 1), (18, 2), (19, 1), (20, 3), (21, 1), (22, 4), (144, 5), (145, 5), (146, 5), (147, 5), (148, 5), (149, 5), (150, 5)]⟩
def bank395 : Array TriangleSevenLiftSeed := #[liftSeeds18[19]'(by decide), liftSeeds2[21]'(by decide), liftSeeds3[5]'(by decide), liftSeeds3[23]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked395 : row395.checked bank395 = true := by decide +kernel

def row396 : ShortRow := ⟨35661038111, [4], true, [7906217591376, 7906711077400, 7906720907824, 7922821137168], [519], [(16, 0), (17, 1), (18, 2), (19, 1), (20, 3), (21, 1), (22, 4), (144, 5), (145, 5), (146, 5), (147, 5), (148, 5), (149, 5), (150, 5)]⟩
def bank396 : Array TriangleSevenLiftSeed := #[liftSeeds18[19]'(by decide), liftSeeds2[21]'(by decide), liftSeeds3[5]'(by decide), liftSeeds3[23]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked396 : row396.checked bank396 = true := by decide +kernel

def row397 : ShortRow := ⟨35661038135, [4], true, [7906217591888, 7906711077912, 7906720908336, 7922821137680], [519], [(16, 0), (17, 1), (18, 2), (19, 1), (20, 3), (21, 1), (22, 4), (144, 5), (145, 5), (146, 5), (147, 5), (148, 5), (149, 5), (150, 5)]⟩
def bank397 : Array TriangleSevenLiftSeed := #[liftSeeds18[19]'(by decide), liftSeeds2[21]'(by decide), liftSeeds3[5]'(by decide), liftSeeds3[23]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked397 : row397.checked bank397 = true := by decide +kernel

def row398 : ShortRow := ⟨35661040143, [8], true, [5287428391696, 5854288577282, 7779507667776, 7924462814080, 8053311832836, 7906710340105], [], [(256, 0), (257, 0), (264, 0), (288, 1), (289, 2), (296, 1)]⟩
def bank398 : Array TriangleSevenLiftSeed := #[liftSeeds9[0]'(by decide), liftSeeds9[22]'(by decide), liftSeeds21[27]'(by decide)]
theorem checked398 : row398.checked bank398 = true := by decide +kernel

def row399 : ShortRow := ⟨35661040151, [8], true, [4994226144001, 7779507668288, 7922821137680, 7924462814592, 8053311833348, 7906710340618], [], [(256, 0), (258, 1), (264, 2), (288, 3), (290, 4), (296, 2)]⟩
def bank399 : Array TriangleSevenLiftSeed := #[liftSeeds8[31]'(by decide), liftSeeds9[6]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked399 : row399.checked bank399 = true := by decide +kernel

def row400 : ShortRow := ⟨35661040159, [8], true, [4994226144001, 5287428391696, 5854288577282, 7779507667776, 7924462814080, 8053311832836], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank400 : Array TriangleSevenLiftSeed := #[liftSeeds9[0]'(by decide), liftSeeds33[19]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked400 : row400.checked bank400 = true := by decide +kernel

def row401 : ShortRow := ⟨35661040175, [8], true, [5287428391696, 5854288577282, 7193249399553, 7779507667776, 7924462814080, 8053311832836], [], [(256, 0), (264, 0), (288, 1), (296, 1)]⟩
def bank401 : Array TriangleSevenLiftSeed := #[liftSeeds9[0]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked401 : row401.checked bank401 = true := by decide +kernel

def row402 : ShortRow := ⟨35661040183, [8], true, [4994226144001, 7193249400066, 7779507668288, 7922821137680, 7924462814592, 8053311833348], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank402 : Array TriangleSevenLiftSeed := #[liftSeeds8[31]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked402 : row402.checked bank402 = true := by decide +kernel

def row403 : ShortRow := ⟨35661041175, [8], true, [4994226144001, 7922756010768, 7923955319616, 7924462814592, 8053311833348, 7906710340618], [], [(256, 0), (258, 1), (264, 2), (288, 3), (290, 4), (296, 2)]⟩
def bank403 : Array TriangleSevenLiftSeed := #[liftSeeds8[31]'(by decide), liftSeeds9[6]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked403 : row403.checked bank403 = true := by decide +kernel

def row404 : ShortRow := ⟨35661041183, [8], true, [4994226144001, 5287428391696, 5854288577282, 7779507667776, 7924462814080, 8053311832836], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank404 : Array TriangleSevenLiftSeed := #[liftSeeds9[0]'(by decide), liftSeeds33[19]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked404 : row404.checked bank404 = true := by decide +kernel

def row405 : ShortRow := ⟨35661041207, [8], true, [4994226144001, 7193249400066, 7922756010768, 7923955319616, 7924462814592, 8053311833348], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank405 : Array TriangleSevenLiftSeed := #[liftSeeds8[31]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked405 : row405.checked bank405 = true := by decide +kernel

def row406 : ShortRow := ⟨35661042199, [8], true, [4994226144001, 7486451647760, 7779507668288, 7924462814592, 8053311833348, 7906710340618], [], [(256, 0), (258, 1), (264, 2), (288, 3), (290, 4), (296, 2)]⟩
def bank406 : Array TriangleSevenLiftSeed := #[liftSeeds25[30]'(by decide), liftSeeds9[7]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked406 : row406.checked bank406 = true := by decide +kernel

def row407 : ShortRow := ⟨35661042207, [8], true, [4994226144001, 5854288577282, 7486451647248, 7779507667776, 7924462814080, 8053311832836], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank407 : Array TriangleSevenLiftSeed := #[liftSeeds25[30]'(by decide), liftSeeds33[19]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked407 : row407.checked bank407 = true := by decide +kernel

def row408 : ShortRow := ⟨35661042231, [8], true, [4994226144001, 7193249400066, 7486451647760, 7779507668288, 7924462814592, 8053311833348], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank408 : Array TriangleSevenLiftSeed := #[liftSeeds25[30]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked408 : row408.checked bank408 = true := by decide +kernel

def row409 : ShortRow := ⟨35661044239, [8], true, [5287428391696, 5854288577282, 7779507667776, 7924462814080, 8053311832836, 7906710340105], [], [(256, 0), (257, 0), (264, 0), (288, 1), (289, 2), (296, 1)]⟩
def bank409 : Array TriangleSevenLiftSeed := #[liftSeeds9[0]'(by decide), liftSeeds9[22]'(by decide), liftSeeds21[27]'(by decide)]
theorem checked409 : row409.checked bank409 = true := by decide +kernel

def row410 : ShortRow := ⟨35661044247, [8], true, [4994226144001, 7486451647760, 7779507668288, 7924462814592, 8053311833348, 7906710340618], [], [(256, 0), (258, 1), (264, 2), (288, 3), (290, 4), (296, 2)]⟩
def bank410 : Array TriangleSevenLiftSeed := #[liftSeeds8[31]'(by decide), liftSeeds9[6]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked410 : row410.checked bank410 = true := by decide +kernel

def row411 : ShortRow := ⟨35661044255, [8], true, [4994226144001, 5287428391696, 5854288577282, 7779507667776, 7924462814080, 8053311832836], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank411 : Array TriangleSevenLiftSeed := #[liftSeeds9[0]'(by decide), liftSeeds33[19]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked411 : row411.checked bank411 = true := by decide +kernel

def row412 : ShortRow := ⟨35661044271, [8], true, [5287428391696, 5854288577282, 7193249399553, 7779507667776, 7924462814080, 8053311832836], [], [(256, 0), (264, 0), (288, 1), (296, 1)]⟩
def bank412 : Array TriangleSevenLiftSeed := #[liftSeeds9[0]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked412 : row412.checked bank412 = true := by decide +kernel

def row413 : ShortRow := ⟨35661044279, [8], true, [4994226144001, 7193249400066, 7486451647760, 7779507668288, 7924462814592, 8053311833348], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank413 : Array TriangleSevenLiftSeed := #[liftSeeds8[31]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked413 : row413.checked bank413 = true := by decide +kernel

def row414 : ShortRow := ⟨35669426711, [0], true, [4994226144001, 7906710340105, 7906217591888, 7906720908336, 7906846737504, 7908356687040], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 4), (21, 5), (33, 6), (35, 6), (37, 6), (65, 7), (67, 7), (69, 7), (129, 8), (131, 9), (133, 10), (145, 11), (147, 11), (149, 11), (161, 6), (163, 6), (165, 6)]⟩
def bank414 : Array TriangleSevenLiftSeed := #[liftSeeds0[24]'(by decide), liftSeeds1[3]'(by decide), liftSeeds1[6]'(by decide), liftSeeds2[24]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds0[3]'(by decide), liftSeeds7[6]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked414 : row414.checked bank414 = true := by decide +kernel

def row415 : ShortRow := ⟨35669426719, [0], true, [4994226144001, 7906710340105, 7906217591376, 7906720907824, 7906846736992, 7908356686528], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 4), (21, 5), (33, 6), (35, 6), (37, 6), (65, 7), (67, 7), (69, 7), (129, 8), (131, 9), (133, 10), (145, 11), (147, 11), (149, 11), (161, 6), (163, 6), (165, 6)]⟩
def bank415 : Array TriangleSevenLiftSeed := #[liftSeeds0[19]'(by decide), liftSeeds1[3]'(by decide), liftSeeds1[6]'(by decide), liftSeeds2[24]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds0[3]'(by decide), liftSeeds7[6]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked415 : row415.checked bank415 = true := by decide +kernel

def row416 : ShortRow := ⟨35669426743, [5], true, [7906720908336, 7906846737504, 7923393266976, 7906710340105, 7906710340618], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 5), (160, 6), (161, 1), (162, 2), (163, 1), (164, 6), (165, 1), (166, 2), (168, 7), (172, 7)]⟩
def bank416 : Array TriangleSevenLiftSeed := #[liftSeeds20[24]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[25]'(by decide), liftSeeds5[6]'(by decide), liftSeeds31[29]'(by decide), liftSeeds8[13]'(by decide), liftSeeds32[13]'(by decide)]
theorem checked416 : row416.checked bank416 = true := by decide +kernel

def row417 : ShortRow := ⟨35669426839, [5], true, [7906720785448, 7906720908336, 7906846737504, 7923393266976], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (160, 4), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank417 : Array TriangleSevenLiftSeed := #[liftSeeds20[25]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[15]'(by decide), liftSeeds8[14]'(by decide)]
theorem checked417 : row417.checked bank417 = true := by decide +kernel

def row418 : ShortRow := ⟨35677815319, [5], true, [7906720908336, 7906846737504, 7923393266976, 7906710340105, 7906710340618], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 4), (160, 5), (161, 1), (162, 2), (163, 1), (164, 5), (165, 1), (166, 2), (168, 6), (172, 6)]⟩
def bank418 : Array TriangleSevenLiftSeed := #[liftSeeds20[26]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[25]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide), liftSeeds32[13]'(by decide)]
theorem checked418 : row418.checked bank418 = true := by decide +kernel

def row419 : ShortRow := ⟨35677815327, [5], true, [7906720907824, 7906846736992, 7923393266464, 7906710340105, 7906710340618], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 4), (160, 5), (161, 1), (162, 2), (163, 1), (164, 5), (165, 1), (166, 2), (168, 6), (172, 6)]⟩
def bank419 : Array TriangleSevenLiftSeed := #[liftSeeds20[26]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[25]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide), liftSeeds32[13]'(by decide)]
theorem checked419 : row419.checked bank419 = true := by decide +kernel

def row420 : ShortRow := ⟨35677815351, [5], true, [7906720908336, 7906846737504, 7923393266976, 7906710340105, 7906710340618], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 4), (160, 5), (161, 1), (162, 2), (163, 1), (164, 5), (165, 1), (166, 2), (168, 6), (172, 6)]⟩
def bank420 : Array TriangleSevenLiftSeed := #[liftSeeds20[26]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[25]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide), liftSeeds32[13]'(by decide)]
theorem checked420 : row420.checked bank420 = true := by decide +kernel

def row421 : ShortRow := ⟨35677815447, [5], true, [7906720785448, 7906720908336, 7906846737504, 7923393266976], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (160, 4), (161, 1), (162, 2), (163, 1), (164, 4), (165, 1), (166, 2)]⟩
def bank421 : Array TriangleSevenLiftSeed := #[liftSeeds20[26]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[15]'(by decide), liftSeeds8[24]'(by decide)]
theorem checked421 : row421.checked bank421 = true := by decide +kernel

def row422 : ShortRow := ⟨35694592543, [8], true, [4994226144001, 5854288577282, 7779507667776, 7922821137168, 7923393266464, 7924462814080, 8053311832836], [], [(256, 0), (264, 1)]⟩
def bank422 : Array TriangleSevenLiftSeed := #[liftSeeds33[16]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked422 : row422.checked bank422 = true := by decide +kernel

def row423 : ShortRow := ⟨35694592567, [8], true, [4994226144001, 7193249400066, 7779507668288, 7922821137680, 7923393266976, 7924462814592, 8053311833348], [], [(256, 0), (264, 1)]⟩
def bank423 : Array TriangleSevenLiftSeed := #[liftSeeds33[16]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked423 : row423.checked bank423 = true := by decide +kernel

def row424 : ShortRow := ⟨36105634351, [3, 4, 5, 6, 8], false, [5707687084553, 5707697652272, 5709333430976, 5854288577282, 8008720524300, 7193249399553, 5707823481440, 5707687821848, 5725439558528, 7906710340618, 8053311832836], [519], [(17, 0), (18, 1), (19, 0), (20, 2), (21, 0), (22, 1), (33, 3), (34, 4), (35, 3), (36, 5), (37, 3), (38, 4), (40, 6), (65, 7), (66, 8), (67, 8), (68, 9), (69, 7), (70, 8), (72, 10), (80, 11), (81, 0), (82, 1), (83, 0), (84, 11), (85, 0), (86, 1), (136, 12), (144, 13), (145, 0), (146, 1), (147, 0), (148, 14), (149, 0), (150, 1), (160, 15), (161, 3), (162, 15), (163, 3), (164, 15), (165, 3), (166, 15), (168, 15), (264, 16), (272, 17), (288, 18), (296, 18), (320, 19), (328, 16), (336, 11)]⟩
def bank424 : Array TriangleSevenLiftSeed := #[liftSeeds2[25]'(by decide), liftSeeds3[8]'(by decide), liftSeeds3[26]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds5[15]'(by decide), liftSeeds5[16]'(by decide), liftSeeds23[9]'(by decide), liftSeeds6[0]'(by decide), liftSeeds6[12]'(by decide), liftSeeds32[17]'(by decide), liftSeeds8[11]'(by decide), liftSeeds8[2]'(by decide), liftSeeds25[11]'(by decide), liftSeeds33[20]'(by decide), liftSeeds33[1]'(by decide), liftSeeds9[22]'(by decide), liftSeeds27[18]'(by decide)]
theorem checked424 : row424.checked bank424 = true := by decide +kernel

def row425 : ShortRow := ⟨36105634359, [3, 4, 5, 6, 8], false, [4994226144001, 7906710340618, 7906720908336, 7908356687040, 8008720524300, 7193249400066, 7906846737504, 7906711077912, 7924462814592, 5707687084553, 8053311833348], [519], [(17, 0), (18, 1), (19, 0), (20, 2), (21, 0), (22, 3), (33, 4), (34, 5), (35, 4), (36, 6), (37, 4), (38, 5), (40, 7), (65, 8), (66, 9), (67, 8), (68, 10), (69, 8), (70, 10), (72, 11), (80, 12), (81, 8), (82, 12), (83, 8), (84, 10), (85, 8), (86, 10), (136, 13), (144, 14), (145, 14), (146, 14), (147, 14), (148, 14), (149, 14), (150, 14), (160, 15), (161, 4), (162, 5), (163, 4), (164, 15), (165, 4), (166, 5), (168, 15), (264, 16), (272, 17), (288, 18), (296, 16), (320, 19), (328, 16), (336, 17)]⟩
def bank425 : Array TriangleSevenLiftSeed := #[liftSeeds2[25]'(by decide), liftSeeds3[9]'(by decide), liftSeeds19[20]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds0[3]'(by decide), liftSeeds23[7]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[12]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds25[11]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds0[10]'(by decide), liftSeeds9[24]'(by decide)]
theorem checked425 : row425.checked bank425 = true := by decide +kernel

def row426 : ShortRow := ⟨36105634383, [1, 3, 5, 6, 8], false, [5707687084553, 5707697652272, 5709333430976, 5854288577282, 8008720524300, 8053311832836, 5707823481440, 5707687821848, 5725439558528, 5707697529384, 7906710340618], [519], [(3, 0), (6, 1), (18, 2), (19, 2), (22, 2), (33, 3), (34, 4), (35, 3), (36, 5), (37, 3), (38, 4), (65, 6), (66, 7), (67, 7), (68, 8), (69, 8), (70, 7), (72, 9), (80, 10), (81, 11), (82, 2), (83, 2), (84, 8), (85, 8), (86, 2), (130, 12), (131, 12), (134, 13), (136, 14), (146, 2), (147, 2), (150, 2), (160, 15), (161, 3), (162, 4), (163, 3), (164, 13), (165, 3), (166, 4), (257, 16), (264, 17), (272, 18), (273, 18), (288, 19), (289, 3), (320, 20), (321, 21), (328, 9), (336, 18), (337, 18)]⟩
def bank426 : Array TriangleSevenLiftSeed := #[liftSeeds12[26]'(by decide), liftSeeds16[18]'(by decide), liftSeeds3[8]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds4[26]'(by decide), liftSeeds31[31]'(by decide), liftSeeds5[16]'(by decide), liftSeeds23[9]'(by decide), liftSeeds6[0]'(by decide), liftSeeds23[19]'(by decide), liftSeeds23[27]'(by decide), liftSeeds7[20]'(by decide), liftSeeds8[2]'(by decide), liftSeeds32[17]'(by decide), liftSeeds25[12]'(by decide), liftSeeds26[20]'(by decide), liftSeeds9[18]'(by decide), liftSeeds33[1]'(by decide), liftSeeds9[22]'(by decide), liftSeeds27[19]'(by decide), liftSeeds33[4]'(by decide)]
theorem checked426 : row426.checked bank426 = true := by decide +kernel

def row427 : ShortRow := ⟨36105634583, [7], true, [7908356687040, 7924462814592, 5707687084553, 7906720908336, 7906710340618, 8008720524300, 7324210111528, 7906711077912], [519], [(128, 0), (129, 0), (130, 0), (131, 1), (132, 2), (133, 3), (134, 4), (136, 5), (144, 6), (145, 6), (146, 6), (147, 6), (148, 6), (149, 6), (150, 6), (160, 7), (161, 8), (162, 9), (163, 8), (164, 7), (165, 8), (166, 9)]⟩
def bank427 : Array TriangleSevenLiftSeed := #[liftSeeds6[22]'(by decide), liftSeeds7[25]'(by decide), liftSeeds25[4]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds8[15]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked427 : row427.checked bank427 = true := by decide +kernel

def row428 : ShortRow := ⟨36105634599, [0, 3, 5, 6, 8], false, [5707687084553, 7193249400066, 7193253455040, 7195361092656, 8008720524300, 7193249399553, 7193347826784, 7193249523072, 7235626411032, 7324210111528, 7906710340618], [519], [(3, 0), (5, 1), (17, 2), (19, 2), (21, 2), (33, 3), (34, 4), (35, 3), (36, 5), (37, 5), (38, 5), (65, 6), (66, 7), (67, 6), (68, 8), (69, 6), (70, 7), (72, 9), (80, 10), (81, 2), (82, 10), (83, 2), (84, 10), (85, 2), (86, 10), (129, 11), (131, 12), (133, 11), (136, 13), (145, 2), (147, 2), (149, 2), (160, 14), (161, 14), (162, 14), (163, 14), (164, 14), (165, 14), (166, 14), (260, 15), (264, 16), (272, 17), (276, 17), (288, 18), (292, 5), (320, 19), (324, 20), (328, 16), (336, 10), (340, 10)]⟩
def bank428 : Array TriangleSevenLiftSeed := #[liftSeeds12[27]'(by decide), liftSeeds15[3]'(by decide), liftSeeds2[25]'(by decide), liftSeeds4[12]'(by decide), liftSeeds4[14]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[15]'(by decide), liftSeeds23[7]'(by decide), liftSeeds32[4]'(by decide), liftSeeds6[1]'(by decide), liftSeeds6[12]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds32[16]'(by decide), liftSeeds25[11]'(by decide), liftSeeds27[2]'(by decide), liftSeeds33[20]'(by decide), liftSeeds33[2]'(by decide), liftSeeds9[23]'(by decide), liftSeeds27[20]'(by decide), liftSeeds33[5]'(by decide)]
theorem checked428 : row428.checked bank428 = true := by decide +kernel

def row429 : ShortRow := ⟨36105634615, [7], true, [7908356687040, 7924462814592, 5707687084553, 7906720908336, 7906710340618, 8008720524300, 7324210111528, 7906711077912], [519], [(128, 0), (129, 1), (130, 2), (131, 3), (132, 4), (133, 5), (134, 2), (136, 6), (144, 7), (145, 7), (146, 7), (147, 7), (148, 7), (149, 7), (150, 7), (160, 8), (161, 9), (162, 10), (163, 9), (164, 8), (165, 9), (166, 10)]⟩
def bank429 : Array TriangleSevenLiftSeed := #[liftSeeds6[22]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds7[25]'(by decide), liftSeeds25[4]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds25[11]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked429 : row429.checked bank429 = true := by decide +kernel

def row430 : ShortRow := ⟨36105634727, [7], true, [7193249523072, 7193253455040, 5707687084553, 7195361092656, 7906710340618, 8008720524300, 7235626411032, 7906720785448], [519, 534], [(128, 0), (129, 1), (130, 2), (131, 2), (132, 0), (133, 1), (134, 2), (136, 3), (144, 4), (145, 5), (146, 2), (147, 5), (148, 4), (149, 5), (160, 6), (161, 6), (162, 6), (163, 6), (164, 6), (165, 6), (166, 6)]⟩
def bank430 : Array TriangleSevenLiftSeed := #[liftSeeds24[4]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds32[16]'(by decide), liftSeeds8[12]'(by decide), liftSeeds2[25]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked430 : row430.checked bank430 = true := by decide +kernel

def row431 : ShortRow := ⟨36105635367, [0, 3, 4, 6, 8], false, [5707687084553, 7193249400066, 7193253455040, 7195361092656, 8008720524300, 7193249399553, 7193347826784, 7193249523072, 7235626411032, 7906710340618, 7195463697168, 5707819303496], [519], [(3, 0), (5, 1), (17, 2), (18, 3), (19, 2), (20, 4), (21, 2), (22, 3), (33, 5), (35, 5), (37, 6), (40, 7), (65, 8), (66, 9), (67, 8), (68, 10), (69, 8), (70, 9), (80, 11), (81, 2), (82, 11), (83, 2), (84, 11), (85, 2), (86, 11), (129, 12), (131, 13), (133, 12), (136, 14), (144, 15), (145, 2), (146, 13), (147, 2), (148, 15), (149, 2), (150, 13), (161, 16), (163, 16), (165, 16), (168, 16), (260, 17), (264, 18), (288, 19), (292, 6), (296, 7), (320, 20), (324, 21)]⟩
def bank431 : Array TriangleSevenLiftSeed := #[liftSeeds12[29]'(by decide), liftSeeds29[14]'(by decide), liftSeeds2[25]'(by decide), liftSeeds3[9]'(by decide), liftSeeds19[21]'(by decide), liftSeeds4[12]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds5[15]'(by decide), liftSeeds23[7]'(by decide), liftSeeds23[11]'(by decide), liftSeeds6[12]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds32[16]'(by decide), liftSeeds8[12]'(by decide), liftSeeds25[11]'(by decide), liftSeeds27[3]'(by decide), liftSeeds33[20]'(by decide), liftSeeds9[23]'(by decide), liftSeeds27[22]'(by decide), liftSeeds33[5]'(by decide)]
theorem checked431 : row431.checked bank431 = true := by decide +kernel

def row432 : ShortRow := ⟨36105635375, [3, 4, 6, 7, 8], false, [5707687084553, 5707697652272, 5709333430976, 5854288577282, 8008720524300, 7193249399553, 5707823481440, 5707687821848, 5725439558528, 7906710340618, 8053311832836, 5707819303496, 7195463697168], [519], [(17, 0), (18, 1), (19, 0), (20, 2), (21, 0), (22, 1), (40, 3), (65, 4), (66, 5), (67, 5), (68, 6), (69, 4), (70, 5), (80, 7), (81, 0), (82, 1), (83, 0), (84, 7), (85, 0), (86, 1), (129, 8), (130, 9), (131, 9), (132, 10), (133, 10), (134, 10), (136, 11), (144, 12), (145, 0), (146, 1), (147, 0), (148, 10), (149, 0), (150, 1), (160, 13), (161, 14), (162, 13), (163, 14), (164, 13), (165, 14), (166, 13), (168, 13), (264, 15), (288, 16), (296, 16), (320, 17)]⟩
def bank432 : Array TriangleSevenLiftSeed := #[liftSeeds2[25]'(by decide), liftSeeds3[8]'(by decide), liftSeeds3[26]'(by decide), liftSeeds5[7]'(by decide), liftSeeds5[15]'(by decide), liftSeeds5[16]'(by decide), liftSeeds23[9]'(by decide), liftSeeds6[12]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds8[2]'(by decide), liftSeeds32[17]'(by decide), liftSeeds8[11]'(by decide), liftSeeds25[11]'(by decide), liftSeeds21[27]'(by decide), liftSeeds33[20]'(by decide), liftSeeds9[22]'(by decide), liftSeeds27[18]'(by decide)]
theorem checked432 : row432.checked bank432 = true := by decide +kernel

def row433 : ShortRow := ⟨36105635383, [3, 4, 6, 7, 8], false, [4994226144001, 5707819303496, 7906720908336, 7193249400066, 7908356687040, 8008720524300, 5707687084553, 7906846737504, 7924462814592, 7906710340618, 4996440441616, 8053311833348, 7906711077912], [519], [(17, 0), (18, 1), (19, 0), (20, 2), (21, 0), (22, 3), (40, 4), (65, 5), (66, 6), (67, 5), (68, 7), (69, 5), (70, 7), (80, 8), (81, 5), (82, 8), (83, 5), (84, 7), (85, 5), (86, 7), (129, 9), (130, 10), (131, 11), (132, 12), (133, 13), (134, 10), (136, 14), (144, 15), (145, 15), (146, 15), (147, 15), (148, 15), (149, 15), (150, 15), (160, 16), (161, 17), (162, 18), (163, 17), (164, 16), (165, 17), (166, 18), (168, 16), (264, 19), (288, 20), (296, 19), (320, 21)]⟩
def bank433 : Array TriangleSevenLiftSeed := #[liftSeeds2[25]'(by decide), liftSeeds3[9]'(by decide), liftSeeds19[20]'(by decide), liftSeeds3[30]'(by decide), liftSeeds5[7]'(by decide), liftSeeds0[3]'(by decide), liftSeeds23[7]'(by decide), liftSeeds23[8]'(by decide), liftSeeds6[12]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds7[25]'(by decide), liftSeeds25[4]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds25[11]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide), liftSeeds9[24]'(by decide)]
theorem checked433 : row433.checked bank433 = true := by decide +kernel

def row434 : ShortRow := ⟨36105635407, [3, 5, 6, 7, 8], false, [5707687084553, 5707697652272, 5709333430976, 5854288577282, 8008720524300, 8053311832836, 5707823481440, 5707687821848, 5725439558528, 5707697529384, 5707819303496, 7906710340618], [519], [(33, 0), (34, 1), (35, 0), (36, 2), (37, 0), (38, 1), (65, 3), (66, 4), (67, 4), (68, 5), (69, 5), (70, 4), (80, 6), (81, 7), (82, 8), (83, 8), (84, 5), (85, 5), (86, 8), (129, 9), (130, 10), (131, 10), (132, 11), (133, 11), (134, 11), (136, 12), (144, 13), (145, 13), (146, 8), (147, 8), (148, 11), (149, 11), (150, 8), (160, 14), (161, 0), (162, 1), (163, 0), (164, 11), (165, 0), (166, 1), (257, 15), (264, 16), (272, 17), (273, 17), (288, 18), (289, 0), (320, 19), (321, 20), (336, 17), (337, 17)]⟩
def bank434 : Array TriangleSevenLiftSeed := #[liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds4[26]'(by decide), liftSeeds31[30]'(by decide), liftSeeds5[16]'(by decide), liftSeeds23[9]'(by decide), liftSeeds23[20]'(by decide), liftSeeds23[27]'(by decide), liftSeeds3[8]'(by decide), liftSeeds24[18]'(by decide), liftSeeds7[20]'(by decide), liftSeeds8[2]'(by decide), liftSeeds32[17]'(by decide), liftSeeds8[11]'(by decide), liftSeeds25[12]'(by decide), liftSeeds26[20]'(by decide), liftSeeds9[18]'(by decide), liftSeeds33[1]'(by decide), liftSeeds9[22]'(by decide), liftSeeds27[21]'(by decide), liftSeeds33[4]'(by decide)]
theorem checked434 : row434.checked bank434 = true := by decide +kernel

def row435 : ShortRow := ⟨36105638415, [0, 3, 4, 6, 8], false, [5707687084553, 5707697652272, 5709333430976, 5854288577282, 8008720524300, 8053311832836, 5707823481440, 5707687821848, 5725439558528, 7906710340618, 7486451647248, 7467151991880], [519], [(3, 0), (5, 1), (17, 2), (18, 3), (19, 3), (20, 4), (21, 4), (22, 3), (33, 5), (35, 5), (37, 5), (40, 6), (65, 7), (66, 8), (67, 8), (68, 9), (69, 9), (70, 8), (80, 10), (81, 11), (82, 3), (83, 3), (84, 9), (85, 9), (86, 3), (129, 12), (131, 13), (133, 14), (136, 15), (144, 16), (145, 16), (146, 3), (147, 3), (148, 14), (149, 14), (150, 3), (161, 5), (163, 5), (165, 5), (168, 15), (257, 17), (264, 18), (288, 19), (289, 5), (296, 19), (320, 20), (321, 21)]⟩
def bank435 : Array TriangleSevenLiftSeed := #[liftSeeds12[30]'(by decide), liftSeeds29[15]'(by decide), liftSeeds19[5]'(by decide), liftSeeds3[8]'(by decide), liftSeeds3[26]'(by decide), liftSeeds21[27]'(by decide), liftSeeds22[13]'(by decide), liftSeeds22[26]'(by decide), liftSeeds5[16]'(by decide), liftSeeds23[9]'(by decide), liftSeeds23[21]'(by decide), liftSeeds23[27]'(by decide), liftSeeds24[19]'(by decide), liftSeeds7[20]'(by decide), liftSeeds8[2]'(by decide), liftSeeds32[17]'(by decide), liftSeeds8[11]'(by decide), liftSeeds26[22]'(by decide), liftSeeds9[18]'(by decide), liftSeeds9[22]'(by decide), liftSeeds27[23]'(by decide), liftSeeds33[4]'(by decide)]
theorem checked435 : row435.checked bank435 = true := by decide +kernel

def row436 : ShortRow := ⟨36105638423, [0, 3, 4, 6, 8], false, [4994226144001, 7467151991880, 7906720908336, 7906710340618, 7908356687040, 8053311833348, 5707687084553, 7906846737504, 7924462814592, 8008720524300, 7486451647760, 7906711077912], [519], [(3, 0), (5, 1), (17, 2), (18, 3), (19, 4), (20, 5), (21, 6), (22, 7), (33, 8), (35, 8), (37, 8), (40, 9), (65, 10), (66, 11), (67, 10), (68, 12), (69, 10), (70, 12), (80, 13), (81, 10), (82, 14), (83, 10), (84, 12), (85, 10), (86, 12), (129, 15), (131, 16), (133, 17), (136, 18), (144, 19), (145, 19), (146, 19), (147, 19), (148, 19), (149, 19), (150, 19), (161, 8), (163, 8), (165, 8), (168, 18), (258, 20), (264, 21), (288, 22), (290, 23), (296, 21), (320, 24), (322, 20)]⟩
def bank436 : Array TriangleSevenLiftSeed := #[liftSeeds12[31]'(by decide), liftSeeds15[7]'(by decide), liftSeeds2[14]'(by decide), liftSeeds19[15]'(by decide), liftSeeds3[14]'(by decide), liftSeeds19[20]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds22[14]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[20]'(by decide), liftSeeds23[8]'(by decide), liftSeeds6[7]'(by decide), liftSeeds6[16]'(by decide), liftSeeds6[30]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds9[7]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide), liftSeeds27[24]'(by decide)]
theorem checked436 : row436.checked bank436 = true := by decide +kernel

def row437 : ShortRow := ⟨36105638431, [3, 4, 6, 7, 8], false, [4994226144001, 5707687821848, 5707823481440, 5709333430976, 5854288577282, 8008720524300, 5707697652272, 5707687084553, 5725439558528, 7906710340618, 8053311832836, 7467151991880, 7486451647248], [519], [(17, 0), (18, 1), (19, 1), (20, 2), (21, 3), (22, 1), (40, 4), (65, 5), (66, 6), (67, 5), (68, 7), (69, 5), (70, 7), (80, 8), (81, 5), (82, 1), (83, 5), (84, 7), (85, 5), (86, 7), (129, 9), (130, 10), (131, 11), (132, 12), (133, 13), (134, 12), (136, 14), (144, 15), (145, 15), (146, 15), (147, 15), (148, 15), (149, 15), (150, 15), (160, 16), (161, 17), (162, 18), (163, 17), (164, 12), (165, 17), (166, 18), (168, 14), (264, 19), (288, 20), (296, 19), (320, 21)]⟩
def bank437 : Array TriangleSevenLiftSeed := #[liftSeeds2[14]'(by decide), liftSeeds3[8]'(by decide), liftSeeds3[26]'(by decide), liftSeeds3[29]'(by decide), liftSeeds22[13]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[16]'(by decide), liftSeeds23[8]'(by decide), liftSeeds6[7]'(by decide), liftSeeds6[30]'(by decide), liftSeeds7[20]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[2]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds32[18]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds33[19]'(by decide), liftSeeds9[22]'(by decide), liftSeeds27[24]'(by decide)]
theorem checked437 : row437.checked bank437 = true := by decide +kernel

def row438 : ShortRow := ⟨36105638439, [3, 5, 6, 7, 8], false, [5707687084553, 7193249400066, 7193253455040, 7195361092656, 8008720524300, 7193249399553, 7193347826784, 7193249523072, 7235626411032, 7906710340618, 7467151991880], [519], [(33, 0), (34, 1), (35, 0), (36, 2), (37, 2), (38, 2), (40, 3), (65, 4), (66, 5), (67, 4), (68, 6), (69, 4), (70, 5), (80, 7), (81, 8), (82, 7), (83, 8), (84, 7), (85, 8), (86, 7), (129, 9), (130, 10), (131, 10), (132, 11), (133, 9), (134, 10), (136, 12), (144, 13), (145, 8), (146, 10), (147, 8), (148, 13), (149, 8), (150, 10), (160, 14), (161, 14), (162, 14), (163, 14), (164, 14), (165, 14), (166, 14), (168, 14), (260, 15), (264, 16), (272, 17), (276, 17), (288, 18), (292, 2), (296, 3), (320, 19), (324, 20), (336, 7), (340, 7)]⟩
def bank438 : Array TriangleSevenLiftSeed := #[liftSeeds4[12]'(by decide), liftSeeds4[14]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds5[15]'(by decide), liftSeeds23[7]'(by decide), liftSeeds32[3]'(by decide), liftSeeds6[12]'(by decide), liftSeeds2[25]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds25[1]'(by decide), liftSeeds32[16]'(by decide), liftSeeds8[12]'(by decide), liftSeeds25[11]'(by decide), liftSeeds27[4]'(by decide), liftSeeds33[20]'(by decide), liftSeeds33[2]'(by decide), liftSeeds9[23]'(by decide), liftSeeds27[25]'(by decide), liftSeeds33[5]'(by decide)]
theorem checked438 : row438.checked bank438 = true := by decide +kernel

def row439 : ShortRow := ⟨36105638447, [3, 4, 6, 7, 8], false, [5707687084553, 5707697652272, 5709333430976, 5854288577282, 8008720524300, 7193249399553, 5707823481440, 5707687821848, 5725439558528, 7906710340618, 8053311832836, 7467151991880, 7486451647248], [519], [(17, 0), (18, 1), (19, 0), (20, 2), (21, 0), (22, 1), (40, 3), (65, 4), (66, 5), (67, 5), (68, 6), (69, 4), (70, 5), (80, 7), (81, 0), (82, 1), (83, 0), (84, 7), (85, 0), (86, 1), (129, 8), (130, 9), (131, 9), (132, 10), (133, 10), (134, 10), (136, 11), (144, 12), (145, 0), (146, 1), (147, 0), (148, 10), (149, 0), (150, 1), (160, 13), (161, 14), (162, 13), (163, 14), (164, 13), (165, 14), (166, 13), (168, 13), (264, 15), (288, 16), (296, 16), (320, 17)]⟩
def bank439 : Array TriangleSevenLiftSeed := #[liftSeeds2[25]'(by decide), liftSeeds3[8]'(by decide), liftSeeds3[26]'(by decide), liftSeeds5[7]'(by decide), liftSeeds5[15]'(by decide), liftSeeds5[16]'(by decide), liftSeeds23[9]'(by decide), liftSeeds6[12]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds8[2]'(by decide), liftSeeds32[17]'(by decide), liftSeeds8[11]'(by decide), liftSeeds25[11]'(by decide), liftSeeds21[27]'(by decide), liftSeeds33[20]'(by decide), liftSeeds9[22]'(by decide), liftSeeds27[18]'(by decide)]
theorem checked439 : row439.checked bank439 = true := by decide +kernel

def row440 : ShortRow := ⟨36105638455, [0, 3, 4, 6, 8], false, [4994226144001, 7467151991880, 7906720908336, 7193249400066, 7908356687040, 8008720524300, 5707687084553, 7906846737504, 7924462814592, 7906710340618, 7486451647760, 8053311833348, 7906711077912], [519], [(3, 0), (5, 1), (17, 2), (18, 3), (19, 2), (20, 4), (21, 2), (22, 5), (33, 6), (35, 6), (37, 6), (40, 7), (65, 8), (66, 9), (67, 8), (68, 10), (69, 8), (70, 10), (80, 11), (81, 8), (82, 11), (83, 8), (84, 10), (85, 8), (86, 10), (129, 12), (131, 13), (133, 14), (136, 15), (144, 16), (145, 16), (146, 16), (147, 16), (148, 16), (149, 16), (150, 16), (161, 6), (163, 6), (165, 6), (168, 17), (264, 18), (288, 19), (296, 18), (320, 20)]⟩
def bank440 : Array TriangleSevenLiftSeed := #[liftSeeds12[31]'(by decide), liftSeeds15[7]'(by decide), liftSeeds2[25]'(by decide), liftSeeds3[9]'(by decide), liftSeeds19[20]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds5[7]'(by decide), liftSeeds0[3]'(by decide), liftSeeds23[7]'(by decide), liftSeeds23[8]'(by decide), liftSeeds6[12]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds25[11]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide), liftSeeds9[24]'(by decide)]
theorem checked440 : row440.checked bank440 = true := by decide +kernel

def row441 : ShortRow := ⟨36105638567, [7], true, [7193249523072, 7193253455040, 5707687084553, 7195361092656, 7906710340618, 8008720524300, 7235626411032, 7906720785448], [519], [(128, 0), (129, 1), (130, 2), (131, 2), (132, 0), (133, 1), (134, 2), (136, 3), (144, 4), (145, 5), (146, 2), (147, 5), (148, 4), (149, 5), (150, 2), (160, 6), (161, 6), (162, 6), (163, 6), (164, 6), (165, 6), (166, 6)]⟩
def bank441 : Array TriangleSevenLiftSeed := #[liftSeeds24[4]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds32[16]'(by decide), liftSeeds8[12]'(by decide), liftSeeds2[25]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked441 : row441.checked bank441 = true := by decide +kernel

def row442 : ShortRow := ⟨36105638695, [0, 3, 5, 6, 8], false, [5707687084553, 7193249400066, 7193253455040, 7195361092656, 8008720524300, 7193249399553, 7193347826784, 7193249523072, 7235626411032, 7324210111528, 7467151991880, 7906710340618], [519], [(3, 0), (5, 1), (17, 2), (19, 2), (21, 2), (33, 3), (34, 4), (35, 3), (36, 5), (37, 5), (38, 5), (65, 6), (66, 7), (67, 6), (68, 8), (69, 6), (70, 7), (80, 9), (81, 2), (82, 9), (83, 2), (84, 9), (85, 2), (86, 9), (129, 10), (131, 11), (133, 10), (136, 12), (145, 2), (147, 2), (149, 2), (160, 13), (161, 13), (162, 13), (163, 13), (164, 13), (165, 13), (166, 13), (260, 14), (264, 15), (272, 16), (276, 16), (288, 17), (292, 5), (320, 18), (324, 19), (336, 9), (340, 9)]⟩
def bank442 : Array TriangleSevenLiftSeed := #[liftSeeds12[27]'(by decide), liftSeeds15[3]'(by decide), liftSeeds2[25]'(by decide), liftSeeds4[12]'(by decide), liftSeeds4[14]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[15]'(by decide), liftSeeds23[7]'(by decide), liftSeeds32[3]'(by decide), liftSeeds6[12]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds32[16]'(by decide), liftSeeds25[11]'(by decide), liftSeeds27[4]'(by decide), liftSeeds33[20]'(by decide), liftSeeds33[2]'(by decide), liftSeeds9[23]'(by decide), liftSeeds27[20]'(by decide), liftSeeds33[5]'(by decide)]
theorem checked442 : row442.checked bank442 = true := by decide +kernel

def row443 : ShortRow := ⟨36105638823, [1], true, [7193249400066, 7906710340618, 7193253455040, 7195361092656, 7193347826784], [519, 534], [(2, 0), (3, 1), (6, 0), (18, 2), (19, 3), (34, 4), (35, 5), (38, 6), (66, 7), (67, 8), (70, 7), (82, 9), (83, 3), (130, 10), (131, 10), (134, 10), (146, 10), (147, 3), (162, 11), (163, 11), (166, 11)]⟩
def bank443 : Array TriangleSevenLiftSeed := #[liftSeeds28[21]'(by decide), liftSeeds12[27]'(by decide), liftSeeds3[9]'(by decide), liftSeeds2[25]'(by decide), liftSeeds4[14]'(by decide), liftSeeds4[12]'(by decide), liftSeeds21[29]'(by decide), liftSeeds23[7]'(by decide), liftSeeds5[15]'(by decide), liftSeeds6[12]'(by decide), liftSeeds7[21]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked443 : row443.checked bank443 = true := by decide +kernel

def row444 : ShortRow := ⟨36105639439, [1, 3, 4, 6, 8], false, [5707687084553, 5707697652272, 5709333430976, 5854288577282, 8008720524300, 8053311832836, 5707823481440, 5707687821848, 5725439558528, 7906710340618, 7486451647248, 5707819303496], [519], [(3, 0), (6, 1), (17, 2), (18, 3), (19, 3), (20, 4), (21, 4), (22, 3), (34, 5), (35, 6), (38, 5), (40, 7), (65, 8), (66, 9), (67, 9), (68, 10), (69, 10), (70, 9), (80, 11), (81, 12), (82, 3), (83, 3), (84, 10), (85, 10), (86, 3), (130, 13), (131, 13), (134, 14), (136, 15), (144, 16), (145, 16), (146, 3), (147, 3), (148, 14), (149, 14), (150, 3), (162, 5), (163, 6), (166, 5), (168, 15), (257, 17), (264, 18), (288, 19), (289, 6), (296, 19), (320, 20), (321, 21)]⟩
def bank444 : Array TriangleSevenLiftSeed := #[liftSeeds12[28]'(by decide), liftSeeds29[28]'(by decide), liftSeeds19[5]'(by decide), liftSeeds3[8]'(by decide), liftSeeds3[26]'(by decide), liftSeeds4[13]'(by decide), liftSeeds21[27]'(by decide), liftSeeds22[13]'(by decide), liftSeeds22[26]'(by decide), liftSeeds5[16]'(by decide), liftSeeds23[9]'(by decide), liftSeeds23[20]'(by decide), liftSeeds23[27]'(by decide), liftSeeds7[20]'(by decide), liftSeeds8[2]'(by decide), liftSeeds32[17]'(by decide), liftSeeds8[11]'(by decide), liftSeeds26[21]'(by decide), liftSeeds9[18]'(by decide), liftSeeds9[22]'(by decide), liftSeeds27[21]'(by decide), liftSeeds33[4]'(by decide)]
theorem checked444 : row444.checked bank444 = true := by decide +kernel

def row445 : ShortRow := ⟨36105639447, [0, 3, 4, 6, 8], false, [4994226144001, 5707819303496, 7906720908336, 7906710340618, 7908356687040, 8053311833348, 5707687084553, 7906846737504, 7924462814592, 8008720524300, 4996440441616, 7906711077912], [519, 549], [(3, 0), (5, 1), (17, 2), (18, 3), (19, 4), (20, 5), (21, 6), (22, 7), (33, 8), (35, 8), (40, 9), (65, 10), (66, 11), (67, 10), (68, 12), (69, 10), (70, 12), (80, 13), (81, 10), (82, 14), (83, 10), (84, 12), (85, 10), (86, 12), (129, 15), (131, 16), (133, 17), (136, 18), (144, 19), (145, 19), (146, 19), (147, 19), (148, 19), (149, 19), (150, 19), (161, 8), (163, 8), (168, 18), (258, 20), (264, 21), (288, 22), (290, 23), (296, 21), (320, 24), (322, 20)]⟩
def bank445 : Array TriangleSevenLiftSeed := #[liftSeeds12[31]'(by decide), liftSeeds15[7]'(by decide), liftSeeds2[14]'(by decide), liftSeeds19[15]'(by decide), liftSeeds3[14]'(by decide), liftSeeds19[20]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds22[14]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[20]'(by decide), liftSeeds23[8]'(by decide), liftSeeds6[7]'(by decide), liftSeeds6[16]'(by decide), liftSeeds6[30]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds9[7]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide), liftSeeds27[24]'(by decide)]
theorem checked445 : row445.checked bank445 = true := by decide +kernel

def row446 : ShortRow := ⟨36105639455, [3, 4, 6, 7, 8], false, [4994226144001, 5707687821848, 5707823481440, 5709333430976, 5854288577282, 8008720524300, 5707697652272, 5707687084553, 5725439558528, 7906710340618, 8053311832836, 5707819303496, 7486451647248], [519, 549], [(17, 0), (18, 1), (19, 1), (20, 2), (21, 3), (22, 1), (40, 4), (65, 5), (66, 6), (67, 5), (68, 7), (69, 5), (70, 7), (80, 8), (81, 5), (82, 1), (83, 5), (84, 7), (85, 5), (86, 7), (129, 9), (130, 10), (131, 11), (132, 12), (133, 13), (134, 12), (136, 14), (144, 15), (145, 15), (146, 15), (147, 15), (148, 15), (149, 15), (150, 15), (160, 16), (161, 17), (162, 18), (163, 17), (164, 12), (166, 18), (168, 14), (264, 19), (288, 20), (296, 19), (320, 21)]⟩
def bank446 : Array TriangleSevenLiftSeed := #[liftSeeds2[14]'(by decide), liftSeeds3[8]'(by decide), liftSeeds3[26]'(by decide), liftSeeds3[29]'(by decide), liftSeeds22[13]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[16]'(by decide), liftSeeds23[8]'(by decide), liftSeeds6[7]'(by decide), liftSeeds6[30]'(by decide), liftSeeds7[20]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[2]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds25[13]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds33[19]'(by decide), liftSeeds9[22]'(by decide), liftSeeds27[21]'(by decide)]
theorem checked446 : row446.checked bank446 = true := by decide +kernel

def row447 : ShortRow := ⟨36105639463, [0, 3, 4, 6, 8], false, [5707687084553, 7193249400066, 7193253455040, 7195361092656, 8008720524300, 7193249399553, 7193347826784, 7193249523072, 7235626411032, 7906710340618, 7195463697168, 5707819303496], [519, 549], [(3, 0), (5, 1), (17, 2), (18, 3), (19, 2), (20, 4), (21, 2), (22, 3), (33, 5), (35, 5), (40, 6), (65, 7), (66, 8), (67, 7), (68, 9), (69, 7), (70, 8), (80, 10), (81, 2), (82, 10), (83, 2), (84, 10), (85, 2), (86, 10), (129, 11), (131, 12), (133, 11), (136, 13), (144, 14), (145, 2), (146, 12), (147, 2), (148, 14), (149, 2), (150, 12), (161, 15), (163, 15), (168, 15), (260, 16), (264, 17), (288, 18), (292, 19), (296, 6), (320, 20), (324, 21)]⟩
def bank447 : Array TriangleSevenLiftSeed := #[liftSeeds12[29]'(by decide), liftSeeds29[14]'(by decide), liftSeeds2[25]'(by decide), liftSeeds3[9]'(by decide), liftSeeds19[21]'(by decide), liftSeeds4[12]'(by decide), liftSeeds5[7]'(by decide), liftSeeds5[15]'(by decide), liftSeeds23[7]'(by decide), liftSeeds32[3]'(by decide), liftSeeds6[12]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds32[16]'(by decide), liftSeeds8[12]'(by decide), liftSeeds25[11]'(by decide), liftSeeds27[4]'(by decide), liftSeeds33[20]'(by decide), liftSeeds9[23]'(by decide), liftSeeds21[29]'(by decide), liftSeeds27[25]'(by decide), liftSeeds33[5]'(by decide)]
theorem checked447 : row447.checked bank447 = true := by decide +kernel

def row448 : ShortRow := ⟨36105639471, [3, 4, 6, 7, 8], false, [5707687084553, 5707697652272, 5709333430976, 5854288577282, 8008720524300, 7193249399553, 5707823481440, 5707687821848, 5725439558528, 7906710340618, 8053311832836, 5707819303496, 7486451647248], [519, 549], [(17, 0), (18, 1), (19, 0), (20, 2), (21, 0), (22, 1), (40, 3), (65, 4), (66, 5), (67, 5), (68, 6), (69, 4), (70, 5), (80, 7), (81, 0), (82, 1), (83, 0), (84, 7), (85, 0), (86, 1), (129, 8), (130, 9), (131, 9), (132, 10), (133, 10), (134, 10), (136, 11), (144, 12), (145, 0), (146, 1), (147, 0), (148, 10), (149, 0), (150, 1), (160, 13), (161, 14), (162, 13), (163, 14), (164, 13), (166, 13), (168, 13), (264, 15), (288, 16), (296, 16), (320, 17)]⟩
def bank448 : Array TriangleSevenLiftSeed := #[liftSeeds2[25]'(by decide), liftSeeds3[8]'(by decide), liftSeeds3[26]'(by decide), liftSeeds5[7]'(by decide), liftSeeds5[15]'(by decide), liftSeeds5[16]'(by decide), liftSeeds23[9]'(by decide), liftSeeds6[12]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds8[2]'(by decide), liftSeeds32[17]'(by decide), liftSeeds8[11]'(by decide), liftSeeds25[11]'(by decide), liftSeeds21[27]'(by decide), liftSeeds33[20]'(by decide), liftSeeds9[22]'(by decide), liftSeeds27[18]'(by decide)]
theorem checked448 : row448.checked bank448 = true := by decide +kernel

def row449 : ShortRow := ⟨36105639479, [3, 4, 6, 7, 8], false, [4994226144001, 5707819303496, 7906720908336, 7193249400066, 7908356687040, 8008720524300, 5707687084553, 7906846737504, 7924462814592, 7906710340618, 4996440441616, 8053311833348, 7906711077912], [519, 549], [(17, 0), (18, 1), (19, 0), (20, 2), (21, 0), (22, 3), (40, 4), (65, 5), (66, 6), (67, 5), (68, 7), (69, 5), (70, 7), (80, 8), (81, 5), (82, 8), (83, 5), (84, 7), (85, 5), (86, 7), (129, 9), (130, 10), (131, 11), (132, 12), (133, 13), (134, 10), (136, 14), (144, 15), (145, 15), (146, 15), (147, 15), (148, 15), (149, 15), (150, 15), (160, 16), (161, 17), (162, 18), (163, 17), (164, 16), (166, 18), (168, 16), (264, 19), (288, 20), (296, 19), (320, 21)]⟩
def bank449 : Array TriangleSevenLiftSeed := #[liftSeeds2[25]'(by decide), liftSeeds3[9]'(by decide), liftSeeds19[20]'(by decide), liftSeeds3[30]'(by decide), liftSeeds5[7]'(by decide), liftSeeds0[3]'(by decide), liftSeeds23[7]'(by decide), liftSeeds23[8]'(by decide), liftSeeds6[12]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds7[25]'(by decide), liftSeeds25[4]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds25[11]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide), liftSeeds9[24]'(by decide)]
theorem checked449 : row449.checked bank449 = true := by decide +kernel

def row450 : ShortRow := ⟨36105640463, [0, 3, 4, 6, 8], false, [5287428391696, 5707687084553, 5707823481440, 5709333430976, 5854288577282, 8008720524300, 5707697652272, 5725439558528, 7906710340618, 8053311832836, 5707687821848, 7906842559560], [519], [(3, 0), (5, 1), (17, 2), (18, 3), (19, 3), (20, 4), (21, 4), (22, 3), (33, 5), (35, 5), (37, 5), (40, 6), (65, 7), (66, 8), (67, 8), (68, 9), (69, 9), (70, 8), (80, 10), (81, 11), (82, 3), (83, 3), (84, 9), (85, 9), (86, 3), (129, 12), (131, 13), (133, 14), (136, 15), (144, 16), (145, 16), (146, 3), (147, 3), (148, 14), (149, 14), (150, 3), (161, 5), (163, 5), (165, 5), (168, 15), (257, 17), (264, 18), (288, 19), (289, 5), (296, 19), (320, 20), (321, 21)]⟩
def bank450 : Array TriangleSevenLiftSeed := #[liftSeeds28[24]'(by decide), liftSeeds29[15]'(by decide), liftSeeds19[5]'(by decide), liftSeeds3[8]'(by decide), liftSeeds3[26]'(by decide), liftSeeds21[27]'(by decide), liftSeeds21[31]'(by decide), liftSeeds22[26]'(by decide), liftSeeds5[16]'(by decide), liftSeeds23[9]'(by decide), liftSeeds6[5]'(by decide), liftSeeds23[27]'(by decide), liftSeeds24[19]'(by decide), liftSeeds7[20]'(by decide), liftSeeds8[2]'(by decide), liftSeeds32[17]'(by decide), liftSeeds8[11]'(by decide), liftSeeds26[22]'(by decide), liftSeeds9[18]'(by decide), liftSeeds9[22]'(by decide), liftSeeds27[13]'(by decide), liftSeeds33[4]'(by decide)]
theorem checked450 : row450.checked bank450 = true := by decide +kernel

def row451 : ShortRow := ⟨36105640487, [0, 3, 4, 6, 8], false, [5707687084553, 7193249400066, 7193253455040, 7195361092656, 8008720524300, 7193249399553, 7193347826784, 7193249523072, 7235626411032, 7906710340618, 7195463697680, 7906842559560], [519], [(3, 0), (5, 1), (17, 2), (18, 3), (19, 2), (20, 4), (21, 2), (22, 3), (33, 5), (35, 5), (37, 6), (40, 7), (65, 8), (66, 9), (67, 8), (68, 10), (69, 8), (70, 9), (80, 11), (81, 2), (82, 11), (83, 2), (84, 11), (85, 2), (86, 11), (129, 12), (131, 13), (133, 12), (136, 14), (144, 15), (145, 2), (146, 13), (147, 2), (148, 15), (149, 2), (150, 13), (161, 16), (163, 16), (165, 16), (168, 16), (260, 17), (264, 18), (288, 19), (292, 6), (296, 7), (320, 20), (324, 21)]⟩
def bank451 : Array TriangleSevenLiftSeed := #[liftSeeds29[0]'(by decide), liftSeeds29[16]'(by decide), liftSeeds2[25]'(by decide), liftSeeds3[9]'(by decide), liftSeeds31[13]'(by decide), liftSeeds4[12]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds5[15]'(by decide), liftSeeds23[7]'(by decide), liftSeeds32[3]'(by decide), liftSeeds6[12]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds32[16]'(by decide), liftSeeds8[12]'(by decide), liftSeeds25[11]'(by decide), liftSeeds27[4]'(by decide), liftSeeds33[20]'(by decide), liftSeeds9[23]'(by decide), liftSeeds27[25]'(by decide), liftSeeds33[5]'(by decide)]
theorem checked451 : row451.checked bank451 = true := by decide +kernel

def row452 : ShortRow := ⟨36105640495, [3, 4, 6, 7, 8], false, [5287428391696, 5707687084553, 5707823481440, 5709333430976, 5854288577282, 8008720524300, 5707697652272, 5725439558528, 7906710340618, 7193249399553, 5707687821848, 8053311832836, 7906842559560], [519, 550], [(17, 0), (18, 1), (19, 0), (20, 2), (21, 0), (22, 1), (40, 3), (65, 4), (66, 5), (67, 5), (68, 6), (69, 4), (70, 5), (80, 7), (81, 0), (82, 1), (83, 0), (84, 7), (85, 0), (86, 1), (129, 8), (130, 9), (131, 9), (132, 10), (133, 10), (134, 10), (136, 11), (144, 12), (145, 0), (146, 1), (147, 0), (148, 10), (149, 0), (150, 1), (160, 13), (161, 14), (162, 13), (163, 14), (164, 13), (165, 14), (168, 13), (264, 15), (288, 16), (296, 16), (320, 17)]⟩
def bank452 : Array TriangleSevenLiftSeed := #[liftSeeds2[25]'(by decide), liftSeeds3[8]'(by decide), liftSeeds3[26]'(by decide), liftSeeds5[7]'(by decide), liftSeeds5[15]'(by decide), liftSeeds5[16]'(by decide), liftSeeds23[9]'(by decide), liftSeeds6[12]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds8[2]'(by decide), liftSeeds32[17]'(by decide), liftSeeds8[11]'(by decide), liftSeeds25[11]'(by decide), liftSeeds21[27]'(by decide), liftSeeds33[20]'(by decide), liftSeeds9[22]'(by decide), liftSeeds27[18]'(by decide)]
theorem checked452 : row452.checked bank452 = true := by decide +kernel

def row453 : ShortRow := ⟨36105640503, [0, 3, 4, 6, 8], false, [4994226144001, 7906710340618, 7906720908336, 7908356687040, 8008720524300, 7193249400066, 7906846737504, 7486451647760, 5707687084553, 7924462814592, 7906711077912, 8053311833348, 7906842559560], [519], [(3, 0), (5, 1), (17, 2), (18, 3), (19, 2), (20, 4), (21, 2), (22, 5), (33, 6), (35, 6), (37, 6), (40, 7), (65, 8), (66, 9), (67, 8), (68, 10), (69, 8), (70, 10), (80, 11), (81, 8), (82, 11), (83, 8), (84, 10), (85, 8), (86, 10), (129, 12), (131, 13), (133, 14), (136, 15), (144, 16), (145, 16), (146, 16), (147, 16), (148, 16), (149, 16), (150, 16), (161, 6), (163, 6), (165, 6), (168, 17), (264, 18), (288, 19), (296, 18), (320, 20)]⟩
def bank453 : Array TriangleSevenLiftSeed := #[liftSeeds12[31]'(by decide), liftSeeds15[7]'(by decide), liftSeeds2[25]'(by decide), liftSeeds3[9]'(by decide), liftSeeds3[16]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds5[7]'(by decide), liftSeeds0[3]'(by decide), liftSeeds23[7]'(by decide), liftSeeds23[8]'(by decide), liftSeeds6[12]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds25[11]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide), liftSeeds9[24]'(by decide)]
theorem checked453 : row453.checked bank453 = true := by decide +kernel

def row454 : ShortRow := ⟨36105642511, [1, 2, 4, 6, 7], false, [5707685118481, 5707823481440, 5725439558528, 7906710340618, 8008720524300, 5854288577282, 5709333430976, 5707697652272, 5707821515344, 8053311832836, 5707687084553, 7906708374546, 5707687821848, 8016773587988], [519], [(3, 0), (5, 1), (6, 2), (34, 3), (35, 4), (36, 5), (37, 4), (38, 3), (65, 6), (66, 7), (67, 7), (68, 8), (69, 8), (70, 7), (72, 9), (129, 10), (130, 11), (131, 11), (132, 12), (133, 12), (134, 12), (136, 13), (144, 14), (160, 15), (161, 4), (162, 3), (163, 4), (164, 12), (165, 4), (166, 3), (168, 13), (272, 16), (320, 17), (321, 18), (328, 9)]⟩
def bank454 : Array TriangleSevenLiftSeed := #[liftSeeds13[0]'(by decide), liftSeeds15[8]'(by decide), liftSeeds16[19]'(by decide), liftSeeds4[13]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[26]'(by decide), liftSeeds22[27]'(by decide), liftSeeds5[16]'(by decide), liftSeeds23[9]'(by decide), liftSeeds6[0]'(by decide), liftSeeds24[20]'(by decide), liftSeeds7[20]'(by decide), liftSeeds8[2]'(by decide), liftSeeds32[17]'(by decide), liftSeeds8[11]'(by decide), liftSeeds25[14]'(by decide), liftSeeds33[1]'(by decide), liftSeeds27[26]'(by decide), liftSeeds33[4]'(by decide)]
theorem checked454 : row454.checked bank454 = true := by decide +kernel

def row455 : ShortRow := ⟨36105642535, [0, 3, 4, 5, 7], false, [5707685118481, 7193249523072, 7193347826784, 7906710340618, 8008720524300, 7906708374546, 7193249399553, 7193253455040, 7195361092656, 7201400890448, 5707687084553, 7235626411032, 8016773587988, 7193249400066], [519], [(3, 0), (5, 1), (33, 2), (34, 3), (35, 2), (36, 4), (37, 4), (38, 4), (40, 5), (65, 6), (67, 6), (69, 6), (72, 7), (129, 8), (130, 9), (131, 9), (132, 10), (133, 8), (134, 9), (136, 11), (144, 12), (160, 13), (161, 13), (162, 13), (163, 13), (164, 13), (165, 13), (166, 13), (168, 13), (264, 14), (272, 15), (288, 16), (292, 4), (296, 5), (328, 14)]⟩
def bank455 : Array TriangleSevenLiftSeed := #[liftSeeds13[1]'(by decide), liftSeeds15[9]'(by decide), liftSeeds4[12]'(by decide), liftSeeds4[14]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds5[15]'(by decide), liftSeeds6[1]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds25[2]'(by decide), liftSeeds32[16]'(by decide), liftSeeds8[12]'(by decide), liftSeeds25[11]'(by decide), liftSeeds33[20]'(by decide), liftSeeds33[2]'(by decide), liftSeeds9[23]'(by decide)]
theorem checked455 : row455.checked bank455 = true := by decide +kernel

def row456 : ShortRow := ⟨36105642543, [0], true, [5707685118481, 5707687084553, 7193249399553, 5707823481440, 5709333430976], [519], [(1, 0), (3, 0), (5, 0), (33, 1), (35, 1), (37, 1), (65, 2), (67, 3), (69, 2), (129, 4), (131, 5), (133, 6), (161, 1), (163, 1), (165, 1)]⟩
def bank456 : Array TriangleSevenLiftSeed := #[liftSeeds10[17]'(by decide), liftSeeds21[27]'(by decide), liftSeeds5[15]'(by decide), liftSeeds5[16]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds8[2]'(by decide)]
theorem checked456 : row456.checked bank456 = true := by decide +kernel

def row457 : ShortRow := ⟨36105642551, [0, 3, 4, 6, 7], false, [4994226144001, 7906708374546, 7906846737504, 8008720524300, 7908356687040, 7906720908336, 7906710340618, 7924462814592, 5707685118481, 7906844771408, 5707687084553, 7906711077912, 8016773587988, 7193249400066, 8053311833348], [519], [(3, 0), (5, 1), (33, 2), (35, 2), (37, 2), (40, 3), (65, 4), (66, 5), (67, 4), (68, 6), (69, 4), (70, 6), (72, 7), (129, 8), (130, 9), (131, 10), (132, 11), (133, 12), (134, 9), (136, 13), (144, 14), (160, 15), (161, 2), (162, 16), (163, 2), (164, 15), (165, 2), (166, 16), (168, 15), (264, 17), (272, 18), (296, 17), (320, 19), (328, 17)]⟩
def bank457 : Array TriangleSevenLiftSeed := #[liftSeeds13[1]'(by decide), liftSeeds15[9]'(by decide), liftSeeds0[1]'(by decide), liftSeeds5[7]'(by decide), liftSeeds0[3]'(by decide), liftSeeds23[7]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds7[25]'(by decide), liftSeeds25[4]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds25[11]'(by decide), liftSeeds21[28]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds9[24]'(by decide)]
theorem checked457 : row457.checked bank457 = true := by decide +kernel

def row458 : ShortRow := ⟨36105642575, [7], true, [5709333430976, 5725439558528, 5707685118481, 5707697529384, 7906708374546, 8008720524300, 5707687084553, 5707697652272, 5707687821848, 7906710340618, 8016773587988], [519], [(128, 0), (129, 0), (130, 1), (131, 1), (132, 2), (133, 2), (134, 2), (136, 3), (144, 4), (160, 5), (161, 6), (162, 7), (163, 6), (164, 2), (165, 6), (166, 7)]⟩
def bank458 : Array TriangleSevenLiftSeed := #[liftSeeds24[5]'(by decide), liftSeeds7[20]'(by decide), liftSeeds8[2]'(by decide), liftSeeds32[17]'(by decide), liftSeeds8[11]'(by decide), liftSeeds25[12]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide)]
theorem checked458 : row458.checked bank458 = true := by decide +kernel

def row459 : ShortRow := ⟨36105642791, [7], true, [7322098541952, 7322102473920, 5707685118481, 7324210111528, 7906708374546, 8008720524300, 5707687084553, 7195361092656, 7372528493592, 7906710340618, 8016773587988], [519], [(128, 0), (129, 1), (130, 2), (131, 2), (132, 0), (133, 1), (134, 2), (136, 3), (144, 4), (160, 5), (161, 5), (162, 5), (163, 5), (164, 5), (165, 5), (166, 5)]⟩
def bank459 : Array TriangleSevenLiftSeed := #[liftSeeds24[6]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds32[16]'(by decide), liftSeeds8[12]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked459 : row459.checked bank459 = true := by decide +kernel

def row460 : ShortRow := ⟨36105643535, [1], true, [5854288577282, 7906708374546, 7906710340618, 5707823481440, 5709333430976], [519], [(2, 0), (3, 1), (6, 2), (34, 3), (35, 4), (38, 3), (66, 5), (67, 5), (70, 5), (130, 6), (131, 6), (134, 7), (162, 3), (163, 4), (166, 3)]⟩
def bank460 : Array TriangleSevenLiftSeed := #[liftSeeds11[4]'(by decide), liftSeeds12[28]'(by decide), liftSeeds16[19]'(by decide), liftSeeds4[13]'(by decide), liftSeeds21[27]'(by decide), liftSeeds5[16]'(by decide), liftSeeds7[20]'(by decide), liftSeeds8[2]'(by decide)]
theorem checked460 : row460.checked bank460 = true := by decide +kernel

def row461 : ShortRow := ⟨36105646631, [1], true, [7193249400066, 7906708374546, 7906710340618, 7193253455040, 7193347826784], [519], [(2, 0), (3, 0), (6, 0), (34, 1), (35, 2), (38, 3), (66, 4), (67, 5), (70, 4), (130, 6), (131, 6), (134, 6), (162, 7), (163, 7), (166, 7)]⟩
def bank461 : Array TriangleSevenLiftSeed := #[liftSeeds11[5]'(by decide), liftSeeds4[14]'(by decide), liftSeeds4[12]'(by decide), liftSeeds21[29]'(by decide), liftSeeds23[7]'(by decide), liftSeeds5[15]'(by decide), liftSeeds7[21]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked461 : row461.checked bank461 = true := by decide +kernel

def row462 : ShortRow := ⟨36105667111, [1, 3, 5, 7, 8], false, [5707687084553, 7193249400066, 7193253455040, 7195361092656, 8008720524300, 7193249399553, 7193347826784, 5709230826120, 7193249523072, 7235626411032, 7193352004384, 7906710340618], [519], [(3, 0), (6, 1), (18, 2), (19, 3), (22, 2), (33, 4), (34, 5), (35, 4), (36, 6), (37, 6), (38, 6), (40, 7), (66, 8), (67, 9), (70, 8), (72, 10), (82, 11), (83, 3), (86, 11), (129, 12), (130, 13), (131, 13), (132, 14), (133, 12), (134, 13), (144, 15), (145, 3), (146, 13), (147, 3), (148, 15), (149, 3), (150, 13), (160, 16), (161, 16), (162, 16), (163, 16), (164, 16), (165, 16), (166, 16), (260, 17), (264, 18), (272, 19), (276, 19), (320, 20), (324, 21), (328, 18), (336, 11), (340, 11)]⟩
def bank462 : Array TriangleSevenLiftSeed := #[liftSeeds29[3]'(by decide), liftSeeds16[20]'(by decide), liftSeeds3[9]'(by decide), liftSeeds2[25]'(by decide), liftSeeds4[12]'(by decide), liftSeeds4[14]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds23[7]'(by decide), liftSeeds5[15]'(by decide), liftSeeds6[1]'(by decide), liftSeeds6[12]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds25[3]'(by decide), liftSeeds8[12]'(by decide), liftSeeds25[11]'(by decide), liftSeeds27[5]'(by decide), liftSeeds33[20]'(by decide), liftSeeds33[2]'(by decide), liftSeeds27[28]'(by decide), liftSeeds33[5]'(by decide)]
theorem checked462 : row462.checked bank462 = true := by decide +kernel

def row463 : ShortRow := ⟨36105667119, [3, 4, 5, 7, 8], false, [5707687084553, 5707697652272, 5709333430976, 5854288577282, 8008720524300, 7193249399553, 5707823481440, 5707687821848, 5725439558528, 7906710340618, 8053311832836, 5709230826120, 7193352004384], [519], [(17, 0), (18, 1), (19, 0), (20, 2), (21, 0), (22, 1), (33, 3), (34, 4), (35, 3), (36, 5), (37, 3), (38, 4), (40, 6), (72, 7), (80, 8), (81, 0), (82, 1), (83, 0), (84, 8), (85, 0), (86, 1), (129, 9), (130, 10), (131, 10), (132, 11), (133, 11), (134, 11), (144, 12), (145, 0), (146, 1), (147, 0), (148, 11), (149, 0), (150, 1), (160, 13), (161, 3), (162, 13), (163, 3), (164, 13), (165, 3), (166, 13), (264, 14), (272, 15), (320, 16), (328, 14), (336, 8)]⟩
def bank463 : Array TriangleSevenLiftSeed := #[liftSeeds2[25]'(by decide), liftSeeds3[8]'(by decide), liftSeeds3[26]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds6[0]'(by decide), liftSeeds6[12]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds8[2]'(by decide), liftSeeds8[11]'(by decide), liftSeeds25[11]'(by decide), liftSeeds33[20]'(by decide), liftSeeds33[1]'(by decide), liftSeeds27[18]'(by decide)]
theorem checked463 : row463.checked bank463 = true := by decide +kernel

def row464 : ShortRow := ⟨36105667127, [3, 4, 5, 7, 8], false, [4994226144001, 5709230826120, 7906720908336, 7193249400066, 7906846737504, 8008720524300, 7908356687040, 5707687084553, 8053311833348, 7906711077912, 4994328748832, 7906710340618, 7924462814592], [519], [(17, 0), (18, 1), (19, 0), (20, 2), (21, 0), (22, 3), (33, 4), (34, 5), (35, 4), (36, 6), (37, 4), (38, 5), (40, 7), (72, 8), (80, 9), (81, 10), (82, 9), (83, 10), (84, 11), (85, 10), (86, 11), (129, 12), (130, 13), (131, 14), (132, 15), (133, 16), (134, 13), (144, 17), (145, 17), (146, 17), (147, 17), (148, 17), (149, 17), (150, 17), (160, 18), (161, 4), (162, 5), (163, 4), (164, 18), (165, 4), (166, 5), (264, 19), (272, 20), (320, 21), (328, 19), (336, 20)]⟩
def bank464 : Array TriangleSevenLiftSeed := #[liftSeeds2[25]'(by decide), liftSeeds3[9]'(by decide), liftSeeds19[20]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[12]'(by decide), liftSeeds0[3]'(by decide), liftSeeds23[8]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds7[25]'(by decide), liftSeeds25[4]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide), liftSeeds25[11]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds9[24]'(by decide)]
theorem checked464 : row464.checked bank464 = true := by decide +kernel

def row465 : ShortRow := ⟨36105667151, [1], true, [5854288577282, 7906710340618, 5707697652272, 5709333430976, 5707823481440], [519], [(2, 0), (3, 1), (6, 2), (18, 3), (19, 3), (22, 3), (34, 4), (35, 5), (38, 4), (66, 6), (67, 6), (70, 6), (82, 3), (83, 3), (86, 3), (130, 7), (131, 7), (134, 8), (146, 3), (147, 3), (150, 3), (162, 4), (163, 5), (166, 4)]⟩
def bank465 : Array TriangleSevenLiftSeed := #[liftSeeds11[6]'(by decide), liftSeeds12[26]'(by decide), liftSeeds16[18]'(by decide), liftSeeds3[8]'(by decide), liftSeeds4[13]'(by decide), liftSeeds21[27]'(by decide), liftSeeds5[16]'(by decide), liftSeeds7[20]'(by decide), liftSeeds8[2]'(by decide)]
theorem checked465 : row465.checked bank465 = true := by decide +kernel

def row466 : ShortRow := ⟨36105667367, [8], true, [7193249399553, 7193249400066, 7193249523072, 7193352004384, 7235626411032, 8008720524300], [], [(256, 0), (260, 1), (264, 2), (272, 3), (276, 3), (320, 4), (324, 5), (328, 2), (336, 6), (340, 6)]⟩
def bank466 : Array TriangleSevenLiftSeed := #[liftSeeds25[31]'(by decide), liftSeeds27[2]'(by decide), liftSeeds33[20]'(by decide), liftSeeds33[2]'(by decide), liftSeeds27[20]'(by decide), liftSeeds33[5]'(by decide), liftSeeds6[12]'(by decide)]
theorem checked466 : row466.checked bank466 = true := by decide +kernel

def row467 : ShortRow := ⟨36105668111, [1, 2, 3, 5, 6, 7], false, [5707687084553, 5707697652272, 5709333430976, 5854288577282, 8008720524300, 8053311832836, 5707823481440, 5707687821848, 5725439558528, 7906710340618, 5707819303496, 5709230826120], [519], [(3, 0), (5, 1), (6, 2), (18, 3), (19, 3), (20, 4), (21, 4), (22, 3), (33, 5), (34, 6), (35, 5), (36, 7), (37, 5), (38, 6), (40, 8), (65, 9), (66, 10), (67, 10), (68, 11), (69, 11), (70, 10), (80, 12), (81, 13), (82, 3), (83, 3), (84, 11), (85, 11), (86, 3), (129, 14), (130, 15), (131, 15), (132, 16), (133, 16), (134, 16), (144, 17), (145, 17), (146, 3), (147, 3), (148, 16), (149, 16), (150, 3), (160, 18), (161, 5), (162, 6), (163, 5), (164, 16), (165, 5), (166, 6), (264, 19), (288, 20), (289, 5), (296, 20), (320, 21), (321, 22), (336, 23), (337, 23)]⟩
def bank467 : Array TriangleSevenLiftSeed := #[liftSeeds12[28]'(by decide), liftSeeds15[4]'(by decide), liftSeeds29[29]'(by decide), liftSeeds3[8]'(by decide), liftSeeds3[26]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds4[26]'(by decide), liftSeeds31[28]'(by decide), liftSeeds31[30]'(by decide), liftSeeds5[16]'(by decide), liftSeeds23[9]'(by decide), liftSeeds23[20]'(by decide), liftSeeds23[27]'(by decide), liftSeeds24[18]'(by decide), liftSeeds7[20]'(by decide), liftSeeds8[2]'(by decide), liftSeeds8[11]'(by decide), liftSeeds25[15]'(by decide), liftSeeds9[18]'(by decide), liftSeeds9[22]'(by decide), liftSeeds27[21]'(by decide), liftSeeds33[4]'(by decide), liftSeeds33[1]'(by decide)]
theorem checked467 : row467.checked bank467 = true := by decide +kernel

def row468 : ShortRow := ⟨36105668175, [5], true, [5707697529384, 5707697652272, 5707823481440, 5725439558528, 5854288577282, 8053311832836], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (160, 4), (161, 1), (162, 2), (163, 1), (164, 5), (165, 1), (166, 2), (288, 6), (289, 1)]⟩
def bank468 : Array TriangleSevenLiftSeed := #[liftSeeds31[16]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds4[26]'(by decide), liftSeeds25[15]'(by decide), liftSeeds8[2]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked468 : row468.checked bank468 = true := by decide +kernel

def row469 : ShortRow := ⟨36105675279, [8], true, [5725439558528, 5854288577282, 8053311832836, 5707685118481, 5707823481440, 5707687084553, 5707687821848, 5707697652272, 5707821515344], [], [(256, 0), (257, 0), (264, 1), (272, 2), (288, 3), (289, 4), (296, 3), (320, 0), (321, 5), (328, 6)]⟩
def bank469 : Array TriangleSevenLiftSeed := #[liftSeeds26[0]'(by decide), liftSeeds9[18]'(by decide), liftSeeds33[1]'(by decide), liftSeeds9[22]'(by decide), liftSeeds21[27]'(by decide), liftSeeds33[4]'(by decide), liftSeeds6[0]'(by decide)]
theorem checked469 : row469.checked bank469 = true := by decide +kernel

def row470 : ShortRow := ⟨36105765391, [0, 3, 5, 7, 8], false, [5707687084553, 5707697652272, 5709333430976, 5854288577282, 8008720524300, 8053311832836, 5707823481440, 5707687821848, 5725439558528, 7906710340618, 7633042572064, 7613522715784], [519], [(3, 0), (5, 1), (17, 2), (19, 3), (21, 4), (33, 5), (34, 6), (35, 5), (36, 7), (37, 5), (38, 6), (40, 8), (65, 9), (67, 10), (69, 11), (72, 12), (81, 13), (83, 3), (85, 11), (129, 14), (130, 15), (131, 15), (132, 16), (133, 16), (134, 16), (144, 17), (145, 17), (146, 3), (147, 3), (148, 16), (149, 16), (150, 3), (160, 18), (161, 5), (162, 6), (163, 5), (164, 16), (165, 5), (166, 6), (257, 19), (264, 20), (272, 21), (273, 21), (320, 22), (321, 23), (328, 12), (336, 21), (337, 21)]⟩
def bank470 : Array TriangleSevenLiftSeed := #[liftSeeds13[4]'(by decide), liftSeeds15[11]'(by decide), liftSeeds19[6]'(by decide), liftSeeds3[8]'(by decide), liftSeeds3[26]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds4[26]'(by decide), liftSeeds22[15]'(by decide), liftSeeds22[28]'(by decide), liftSeeds5[16]'(by decide), liftSeeds23[9]'(by decide), liftSeeds6[0]'(by decide), liftSeeds23[27]'(by decide), liftSeeds24[21]'(by decide), liftSeeds7[20]'(by decide), liftSeeds8[2]'(by decide), liftSeeds8[11]'(by decide), liftSeeds25[16]'(by decide), liftSeeds26[24]'(by decide), liftSeeds9[18]'(by decide), liftSeeds33[1]'(by decide), liftSeeds27[29]'(by decide), liftSeeds33[4]'(by decide)]
theorem checked470 : row470.checked bank470 = true := by decide +kernel

def row471 : ShortRow := ⟨36105765399, [3, 4, 5, 7, 8], false, [4994226144001, 7613522715784, 7906720908336, 7906710340618, 7908356687040, 8053311833348, 7906846737504, 5707687084553, 7906711077912, 7924462814592, 7633042572576, 8008720524300], [519], [(17, 0), (18, 1), (19, 2), (20, 3), (21, 4), (22, 5), (33, 6), (34, 7), (35, 6), (36, 8), (37, 6), (38, 7), (40, 9), (72, 10), (80, 11), (81, 12), (82, 13), (83, 12), (84, 14), (85, 12), (86, 14), (129, 15), (130, 16), (131, 17), (132, 18), (133, 19), (134, 20), (144, 21), (145, 21), (146, 21), (147, 21), (148, 21), (149, 21), (150, 21), (160, 22), (161, 6), (162, 7), (163, 6), (164, 22), (165, 6), (166, 7), (258, 23), (264, 24), (272, 25), (274, 25), (320, 26), (322, 23), (328, 24), (336, 25), (338, 25)]⟩
def bank471 : Array TriangleSevenLiftSeed := #[liftSeeds2[17]'(by decide), liftSeeds3[2]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[20]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds31[26]'(by decide), liftSeeds5[2]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[9]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[16]'(by decide), liftSeeds23[8]'(by decide), liftSeeds7[1]'(by decide), liftSeeds7[16]'(by decide), liftSeeds7[25]'(by decide), liftSeeds25[4]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds0[7]'(by decide), liftSeeds8[21]'(by decide), liftSeeds32[28]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds27[30]'(by decide)]
theorem checked471 : row471.checked bank471 = true := by decide +kernel

def row472 : ShortRow := ⟨36105765407, [3, 4, 5, 7, 8], false, [4994226144001, 5707687821848, 5707823481440, 5709333430976, 5854288577282, 8008720524300, 5707697652272, 5707687084553, 5725439558528, 7906710340618, 8053311832836, 7613522715784, 7633042572064], [519], [(17, 0), (18, 1), (19, 1), (20, 2), (21, 3), (22, 1), (33, 4), (34, 5), (35, 4), (36, 6), (37, 4), (38, 5), (40, 7), (72, 8), (80, 9), (81, 10), (82, 1), (83, 10), (84, 11), (85, 10), (86, 11), (129, 12), (130, 13), (131, 14), (132, 15), (133, 16), (134, 15), (144, 17), (145, 17), (146, 17), (147, 17), (148, 17), (149, 17), (150, 17), (160, 18), (161, 4), (162, 5), (163, 4), (164, 15), (165, 4), (166, 5), (264, 19), (272, 20), (320, 21), (328, 19), (336, 20)]⟩
def bank472 : Array TriangleSevenLiftSeed := #[liftSeeds2[17]'(by decide), liftSeeds3[8]'(by decide), liftSeeds3[26]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[26]'(by decide), liftSeeds5[2]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[9]'(by decide), liftSeeds0[3]'(by decide), liftSeeds23[8]'(by decide), liftSeeds7[1]'(by decide), liftSeeds7[20]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[2]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide), liftSeeds8[21]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds27[29]'(by decide)]
theorem checked472 : row472.checked bank472 = true := by decide +kernel

def row473 : ShortRow := ⟨36105765423, [3, 4, 5, 7, 8], false, [5707687084553, 5707697652272, 5709333430976, 5854288577282, 8008720524300, 7193249399553, 5707823481440, 5707687821848, 5725439558528, 7906710340618, 8053311832836, 7613522715784, 7633042572064], [519], [(17, 0), (18, 1), (19, 0), (20, 2), (21, 0), (22, 1), (33, 3), (34, 4), (35, 3), (36, 5), (37, 3), (38, 4), (40, 6), (72, 7), (80, 8), (81, 0), (82, 1), (83, 0), (84, 8), (85, 0), (86, 1), (129, 9), (130, 10), (131, 10), (132, 11), (133, 11), (134, 11), (144, 12), (145, 0), (146, 1), (147, 0), (148, 11), (149, 0), (150, 1), (160, 13), (161, 3), (162, 13), (163, 3), (164, 13), (165, 3), (166, 13), (264, 14), (272, 15), (320, 16), (328, 14), (336, 8)]⟩
def bank473 : Array TriangleSevenLiftSeed := #[liftSeeds2[25]'(by decide), liftSeeds3[8]'(by decide), liftSeeds3[26]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds6[0]'(by decide), liftSeeds6[12]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds8[2]'(by decide), liftSeeds8[11]'(by decide), liftSeeds25[11]'(by decide), liftSeeds33[20]'(by decide), liftSeeds33[1]'(by decide), liftSeeds27[18]'(by decide)]
theorem checked473 : row473.checked bank473 = true := by decide +kernel

def row474 : ShortRow := ⟨36105765431, [0, 3, 5, 7, 8], false, [4994226144001, 7613522715784, 7906720908336, 7193249400066, 7906846737504, 8008720524300, 7908356687040, 5707687084553, 8053311833348, 7906711077912, 7633042572576, 7906710340618, 7924462814592], [519], [(3, 0), (5, 1), (17, 2), (19, 2), (21, 2), (33, 3), (34, 4), (35, 3), (36, 5), (37, 3), (38, 4), (40, 6), (65, 7), (67, 7), (69, 7), (72, 8), (81, 7), (83, 7), (85, 7), (129, 9), (130, 10), (131, 11), (132, 12), (133, 13), (134, 10), (144, 14), (145, 14), (146, 14), (147, 14), (148, 14), (149, 14), (150, 14), (160, 15), (161, 3), (162, 4), (163, 3), (164, 15), (165, 3), (166, 4), (264, 16), (272, 17), (320, 18), (328, 16), (336, 17)]⟩
def bank474 : Array TriangleSevenLiftSeed := #[liftSeeds29[1]'(by decide), liftSeeds29[17]'(by decide), liftSeeds2[25]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds0[3]'(by decide), liftSeeds0[5]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds7[25]'(by decide), liftSeeds25[4]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide), liftSeeds25[11]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds9[24]'(by decide)]
theorem checked474 : row474.checked bank474 = true := by decide +kernel

def row475 : ShortRow := ⟨36105765455, [8], true, [5725439558528, 5854288577282, 7633042572064, 8053311832836, 5707687084553, 5707687821848], [], [(256, 0), (257, 1), (264, 2), (272, 3), (273, 3), (320, 4), (321, 5), (328, 6), (336, 3), (337, 3)]⟩
def bank475 : Array TriangleSevenLiftSeed := #[liftSeeds26[1]'(by decide), liftSeeds26[20]'(by decide), liftSeeds9[18]'(by decide), liftSeeds33[1]'(by decide), liftSeeds27[29]'(by decide), liftSeeds33[4]'(by decide), liftSeeds6[0]'(by decide)]
theorem checked475 : row475.checked bank475 = true := by decide +kernel

def row476 : ShortRow := ⟨36105765527, [7], true, [7613522715784, 7908356687040, 7924462814592, 7906720908336], [519], [(128, 0), (129, 1), (130, 2), (131, 3), (132, 4), (133, 5), (134, 6), (144, 7), (145, 7), (146, 7), (147, 7), (148, 7), (149, 7), (150, 7), (160, 8), (161, 9), (162, 10), (163, 9), (164, 8), (165, 9), (166, 10)]⟩
def bank476 : Array TriangleSevenLiftSeed := #[liftSeeds24[7]'(by decide), liftSeeds7[1]'(by decide), liftSeeds7[16]'(by decide), liftSeeds7[25]'(by decide), liftSeeds25[4]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds0[7]'(by decide), liftSeeds8[21]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked476 : row476.checked bank476 = true := by decide +kernel

def row477 : ShortRow := ⟨36105765671, [0], true, [5707687084553, 7193249399553, 7193253455040, 7195361092656, 7193347826784], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 3), (21, 3), (33, 4), (35, 4), (37, 5), (65, 6), (67, 6), (69, 6), (81, 3), (83, 3), (85, 3), (129, 7), (131, 8), (133, 7), (145, 3), (147, 3), (149, 3), (161, 9), (163, 9), (165, 9)]⟩
def bank477 : Array TriangleSevenLiftSeed := #[liftSeeds10[18]'(by decide), liftSeeds12[27]'(by decide), liftSeeds15[3]'(by decide), liftSeeds2[25]'(by decide), liftSeeds4[12]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[15]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked477 : row477.checked bank477 = true := by decide +kernel

def row478 : ShortRow := ⟨36105769495, [8], true, [4994226144001, 7486451647760, 7633042572576, 7924462814592, 8053311833348, 7467151991880, 7906710340618], [], [(256, 0), (258, 1), (264, 2), (320, 3), (322, 1)]⟩
def bank478 : Array TriangleSevenLiftSeed := #[liftSeeds26[2]'(by decide), liftSeeds9[7]'(by decide), liftSeeds33[19]'(by decide), liftSeeds27[16]'(by decide)]
theorem checked478 : row478.checked bank478 = true := by decide +kernel

def row479 : ShortRow := ⟨36105769511, [4], true, [7195361092656, 7235626411032, 7193249399553, 7193253455040, 7193249400066, 7193249523072], [519], [(16, 0), (17, 1), (18, 2), (19, 1), (20, 0), (21, 1), (22, 2), (80, 3), (81, 1), (82, 3), (83, 1), (84, 3), (85, 1), (86, 3), (144, 4), (145, 1), (146, 5), (147, 1), (148, 4), (149, 1), (150, 5), (272, 6), (276, 6), (336, 3), (340, 3)]⟩
def bank479 : Array TriangleSevenLiftSeed := #[liftSeeds18[20]'(by decide), liftSeeds2[25]'(by decide), liftSeeds3[9]'(by decide), liftSeeds6[12]'(by decide), liftSeeds8[12]'(by decide), liftSeeds7[21]'(by decide), liftSeeds33[2]'(by decide)]
theorem checked479 : row479.checked bank479 = true := by decide +kernel

def row480 : ShortRow := ⟨36105769767, [5], true, [7193347826784, 7195361092656, 7324210111528, 7193249399553, 7193249400066, 7193249523072], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 3), (38, 3), (160, 4), (161, 4), (162, 4), (163, 4), (164, 4), (165, 4), (166, 4), (288, 5), (292, 3)]⟩
def bank480 : Array TriangleSevenLiftSeed := #[liftSeeds31[17]'(by decide), liftSeeds4[12]'(by decide), liftSeeds4[14]'(by decide), liftSeeds21[29]'(by decide), liftSeeds25[11]'(by decide), liftSeeds9[23]'(by decide)]
theorem checked480 : row480.checked bank480 = true := by decide +kernel

def row481 : ShortRow := ⟨36105773607, [8], true, [7193249399553, 7193249400066, 7193249523072, 7193347826784, 7235626411032, 8008720524300, 8016773587988, 7195361092656, 7201400890448], [], [(256, 0), (260, 1), (264, 2), (272, 3), (288, 4), (292, 5), (296, 6), (320, 7), (324, 8), (328, 2)]⟩
def bank481 : Array TriangleSevenLiftSeed := #[liftSeeds26[3]'(by decide), liftSeeds27[6]'(by decide), liftSeeds33[20]'(by decide), liftSeeds33[2]'(by decide), liftSeeds9[23]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds27[31]'(by decide), liftSeeds33[5]'(by decide)]
theorem checked481 : row481.checked bank481 = true := by decide +kernel

def row482 : ShortRow := ⟨36105798159, [1, 3, 5, 7, 8], false, [5707687084553, 5707697652272, 5709333430976, 5854288577282, 8008720524300, 8053311832836, 5707823481440, 5707687821848, 5725439558528, 7906710340618, 7633042572064, 5709230826120], [519], [(3, 0), (6, 1), (18, 2), (19, 2), (22, 2), (33, 3), (34, 4), (35, 3), (36, 5), (37, 3), (38, 4), (40, 6), (66, 7), (67, 7), (70, 7), (72, 8), (82, 2), (83, 2), (86, 2), (129, 9), (130, 10), (131, 10), (132, 11), (133, 11), (134, 11), (144, 12), (145, 12), (146, 2), (147, 2), (148, 11), (149, 11), (150, 2), (160, 13), (161, 3), (162, 4), (163, 3), (164, 11), (165, 3), (166, 4), (257, 14), (264, 15), (272, 16), (273, 16), (320, 17), (321, 18), (328, 8), (336, 16), (337, 16)]⟩
def bank482 : Array TriangleSevenLiftSeed := #[liftSeeds13[2]'(by decide), liftSeeds29[30]'(by decide), liftSeeds3[8]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds4[26]'(by decide), liftSeeds22[15]'(by decide), liftSeeds5[16]'(by decide), liftSeeds6[0]'(by decide), liftSeeds24[21]'(by decide), liftSeeds7[20]'(by decide), liftSeeds8[2]'(by decide), liftSeeds8[11]'(by decide), liftSeeds25[15]'(by decide), liftSeeds26[23]'(by decide), liftSeeds9[18]'(by decide), liftSeeds33[1]'(by decide), liftSeeds27[29]'(by decide), liftSeeds33[4]'(by decide)]
theorem checked482 : row482.checked bank482 = true := by decide +kernel

def row483 : ShortRow := ⟨36105798167, [0, 3, 5, 7, 8], false, [4994226144001, 5709230826120, 7906720908336, 7906710340618, 7908356687040, 8053311833348, 7906846737504, 5707687084553, 7906711077912, 7924462814592, 4994328748832, 8008720524300], [519, 581], [(3, 0), (5, 1), (17, 2), (19, 3), (21, 4), (33, 5), (34, 6), (35, 5), (36, 7), (37, 5), (38, 6), (40, 8), (65, 9), (67, 9), (72, 10), (81, 9), (83, 9), (129, 11), (130, 12), (131, 13), (132, 14), (133, 15), (134, 16), (144, 17), (145, 17), (146, 17), (147, 17), (148, 17), (149, 17), (150, 17), (160, 18), (161, 5), (162, 6), (163, 5), (164, 18), (165, 5), (166, 6), (258, 19), (264, 20), (272, 21), (274, 21), (320, 22), (322, 19), (328, 20), (336, 21), (338, 21)]⟩
def bank483 : Array TriangleSevenLiftSeed := #[liftSeeds29[2]'(by decide), liftSeeds29[18]'(by decide), liftSeeds2[17]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds31[26]'(by decide), liftSeeds5[2]'(by decide), liftSeeds0[3]'(by decide), liftSeeds0[5]'(by decide), liftSeeds7[1]'(by decide), liftSeeds7[16]'(by decide), liftSeeds7[25]'(by decide), liftSeeds25[4]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds0[7]'(by decide), liftSeeds8[21]'(by decide), liftSeeds32[28]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds27[15]'(by decide)]
theorem checked483 : row483.checked bank483 = true := by decide +kernel

def row484 : ShortRow := ⟨36105798175, [3, 4, 5, 7, 8], false, [4994226144001, 5707687821848, 5707823481440, 5709230826120, 5854288577282, 5707697652272, 5709333430976, 8008720524300, 8053311832836, 5707687084553, 5725439558528, 7906710340618, 7633042572064], [519, 581], [(17, 0), (18, 1), (19, 1), (20, 2), (21, 3), (22, 1), (33, 4), (34, 5), (35, 4), (36, 6), (37, 4), (38, 5), (40, 7), (72, 8), (80, 9), (81, 10), (82, 1), (83, 10), (84, 11), (86, 11), (129, 12), (130, 13), (131, 14), (132, 15), (133, 16), (134, 15), (144, 17), (145, 17), (146, 17), (147, 17), (148, 17), (149, 17), (150, 17), (160, 18), (161, 4), (162, 5), (163, 4), (164, 15), (165, 4), (166, 5), (264, 19), (272, 20), (320, 21), (328, 19), (336, 20)]⟩
def bank484 : Array TriangleSevenLiftSeed := #[liftSeeds2[17]'(by decide), liftSeeds3[8]'(by decide), liftSeeds3[26]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[26]'(by decide), liftSeeds5[2]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[9]'(by decide), liftSeeds0[3]'(by decide), liftSeeds23[8]'(by decide), liftSeeds7[1]'(by decide), liftSeeds7[20]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[2]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide), liftSeeds8[21]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds27[29]'(by decide)]
theorem checked484 : row484.checked bank484 = true := by decide +kernel

def row485 : ShortRow := ⟨36105798183, [1, 3, 5, 7, 8], false, [5707687084553, 7193249400066, 7193253455040, 7195361092656, 8008720524300, 7193249399553, 7193347826784, 5709230826120, 7193249523072, 7235626411032, 7193352004384, 7906710340618], [519], [(3, 0), (6, 1), (18, 2), (19, 3), (22, 2), (33, 4), (34, 5), (35, 4), (36, 6), (37, 6), (38, 6), (40, 7), (66, 8), (67, 9), (70, 8), (72, 10), (82, 11), (83, 3), (86, 11), (129, 12), (130, 13), (131, 13), (132, 14), (133, 12), (134, 13), (144, 15), (145, 3), (146, 13), (147, 3), (148, 15), (149, 3), (150, 13), (160, 16), (161, 16), (162, 16), (163, 16), (164, 16), (165, 16), (166, 16), (260, 17), (264, 18), (272, 19), (276, 19), (320, 20), (324, 21), (328, 18), (336, 11), (340, 11)]⟩
def bank485 : Array TriangleSevenLiftSeed := #[liftSeeds29[3]'(by decide), liftSeeds16[20]'(by decide), liftSeeds3[9]'(by decide), liftSeeds2[25]'(by decide), liftSeeds4[12]'(by decide), liftSeeds4[14]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds23[7]'(by decide), liftSeeds5[15]'(by decide), liftSeeds6[1]'(by decide), liftSeeds6[12]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds25[3]'(by decide), liftSeeds8[12]'(by decide), liftSeeds25[11]'(by decide), liftSeeds27[6]'(by decide), liftSeeds33[20]'(by decide), liftSeeds33[2]'(by decide), liftSeeds27[31]'(by decide), liftSeeds33[5]'(by decide)]
theorem checked485 : row485.checked bank485 = true := by decide +kernel

def row486 : ShortRow := ⟨36105798191, [3, 4, 5, 7, 8], false, [5707687084553, 5707697652272, 5709333430976, 5854288577282, 8008720524300, 7193249399553, 5707823481440, 5707687821848, 5725439558528, 7906710340618, 8053311832836, 5709230826120, 7633042572064], [519, 581], [(17, 0), (18, 1), (19, 0), (20, 2), (21, 0), (22, 1), (33, 3), (34, 4), (35, 3), (36, 5), (37, 3), (38, 4), (40, 6), (72, 7), (80, 8), (81, 0), (82, 1), (83, 0), (84, 8), (86, 1), (129, 9), (130, 10), (131, 10), (132, 11), (133, 11), (134, 11), (144, 12), (145, 0), (146, 1), (147, 0), (148, 11), (149, 0), (150, 1), (160, 13), (161, 3), (162, 13), (163, 3), (164, 13), (165, 3), (166, 13), (264, 14), (272, 15), (320, 16), (328, 14), (336, 8)]⟩
def bank486 : Array TriangleSevenLiftSeed := #[liftSeeds2[25]'(by decide), liftSeeds3[8]'(by decide), liftSeeds3[26]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds6[0]'(by decide), liftSeeds6[12]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds8[2]'(by decide), liftSeeds8[11]'(by decide), liftSeeds25[11]'(by decide), liftSeeds33[20]'(by decide), liftSeeds33[1]'(by decide), liftSeeds27[18]'(by decide)]
theorem checked486 : row486.checked bank486 = true := by decide +kernel

def row487 : ShortRow := ⟨36105798199, [3, 4, 5, 7, 8], false, [4994226144001, 5709230826120, 7906720908336, 7193249400066, 7906846737504, 8008720524300, 7908356687040, 5707687084553, 8053311833348, 7906711077912, 4994328748832, 7906710340618, 7924462814592], [519, 581], [(17, 0), (18, 1), (19, 0), (20, 2), (21, 0), (22, 3), (33, 4), (34, 5), (35, 4), (36, 6), (37, 4), (38, 5), (40, 7), (72, 8), (80, 9), (81, 10), (82, 9), (83, 10), (84, 11), (86, 11), (129, 12), (130, 13), (131, 14), (132, 15), (133, 16), (134, 13), (144, 17), (145, 17), (146, 17), (147, 17), (148, 17), (149, 17), (150, 17), (160, 18), (161, 4), (162, 5), (163, 4), (164, 18), (165, 4), (166, 5), (264, 19), (272, 20), (320, 21), (328, 19), (336, 20)]⟩
def bank487 : Array TriangleSevenLiftSeed := #[liftSeeds2[25]'(by decide), liftSeeds3[9]'(by decide), liftSeeds3[20]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[12]'(by decide), liftSeeds0[3]'(by decide), liftSeeds23[8]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds7[25]'(by decide), liftSeeds25[4]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide), liftSeeds25[11]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds9[24]'(by decide)]
theorem checked487 : row487.checked bank487 = true := by decide +kernel

def row488 : ShortRow := ⟨36105798223, [8], true, [5725439558528, 5854288577282, 7633042572064, 8053311832836, 5707687084553, 5707687821848], [], [(256, 0), (257, 1), (264, 2), (272, 3), (273, 3), (320, 4), (321, 5), (328, 6), (336, 3), (337, 3)]⟩
def bank488 : Array TriangleSevenLiftSeed := #[liftSeeds26[1]'(by decide), liftSeeds26[20]'(by decide), liftSeeds33[21]'(by decide), liftSeeds33[1]'(by decide), liftSeeds27[29]'(by decide), liftSeeds33[4]'(by decide), liftSeeds6[0]'(by decide)]
theorem checked488 : row488.checked bank488 = true := by decide +kernel

def row489 : ShortRow := ⟨36105798295, [8], true, [4994226144001, 4994328748832, 7924462814592, 8053311833348, 7906710340618, 7906711077912], [], [(256, 0), (258, 1), (264, 2), (272, 3), (274, 3), (320, 4), (322, 4), (328, 2), (336, 3), (338, 3)]⟩
def bank489 : Array TriangleSevenLiftSeed := #[liftSeeds25[22]'(by decide), liftSeeds32[28]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds9[25]'(by decide)]
theorem checked489 : row489.checked bank489 = true := by decide +kernel

def row490 : ShortRow := ⟨36105798439, [8], true, [7193249399553, 7193249400066, 7193249523072, 7193352004384, 7235626411032, 8008720524300], [], [(256, 0), (260, 1), (264, 2), (272, 3), (276, 3), (320, 4), (324, 5), (328, 2), (336, 6), (340, 6)]⟩
def bank490 : Array TriangleSevenLiftSeed := #[liftSeeds25[31]'(by decide), liftSeeds27[2]'(by decide), liftSeeds33[20]'(by decide), liftSeeds33[2]'(by decide), liftSeeds27[20]'(by decide), liftSeeds33[5]'(by decide), liftSeeds6[12]'(by decide)]
theorem checked490 : row490.checked bank490 = true := by decide +kernel

def row491 : ShortRow := ⟨36105830927, [0, 3, 5, 7, 8], false, [5434019316512, 5707687084553, 5709333430976, 5707687821848, 5854288577282, 5707697652272, 8008720524300, 8053311832836, 5707823481440, 5725439558528, 7906710340618, 7908254082184], [519], [(3, 0), (5, 1), (17, 2), (19, 3), (21, 4), (33, 5), (34, 6), (35, 5), (36, 7), (37, 5), (38, 6), (40, 8), (65, 9), (67, 10), (69, 11), (72, 12), (81, 13), (83, 3), (85, 11), (129, 14), (130, 15), (131, 15), (132, 16), (133, 16), (134, 16), (144, 17), (145, 17), (146, 3), (147, 3), (148, 16), (149, 16), (150, 3), (160, 18), (161, 5), (162, 6), (163, 5), (164, 16), (165, 5), (166, 6), (257, 19), (264, 20), (272, 21), (273, 21), (320, 22), (321, 23), (328, 12), (336, 21), (337, 21)]⟩
def bank491 : Array TriangleSevenLiftSeed := #[liftSeeds12[8]'(by decide), liftSeeds15[11]'(by decide), liftSeeds2[15]'(by decide), liftSeeds3[8]'(by decide), liftSeeds3[26]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds4[26]'(by decide), liftSeeds5[1]'(by decide), liftSeeds5[14]'(by decide), liftSeeds5[16]'(by decide), liftSeeds23[9]'(by decide), liftSeeds6[0]'(by decide), liftSeeds23[27]'(by decide), liftSeeds24[16]'(by decide), liftSeeds7[20]'(by decide), liftSeeds8[2]'(by decide), liftSeeds8[11]'(by decide), liftSeeds8[19]'(by decide), liftSeeds9[3]'(by decide), liftSeeds9[18]'(by decide), liftSeeds33[1]'(by decide), liftSeeds9[30]'(by decide), liftSeeds33[4]'(by decide)]
theorem checked491 : row491.checked bank491 = true := by decide +kernel

def row492 : ShortRow := ⟨36105830951, [3, 4, 5, 7, 8], false, [5707687084553, 7193249400066, 7193253455040, 7195361092656, 8008720524300, 7193249399553, 7193347826784, 7193249523072, 7235626411032, 7906710340618, 7193352004896, 7908254082184], [519, 582], [(17, 0), (18, 1), (19, 0), (20, 2), (21, 0), (22, 1), (33, 3), (34, 4), (35, 3), (36, 5), (37, 5), (38, 5), (40, 6), (72, 7), (80, 8), (81, 0), (82, 8), (83, 0), (84, 8), (85, 0), (129, 9), (130, 10), (131, 10), (132, 11), (133, 9), (134, 10), (144, 12), (145, 0), (146, 10), (147, 0), (148, 12), (149, 0), (150, 10), (160, 13), (161, 13), (162, 13), (163, 13), (164, 13), (165, 13), (166, 13), (260, 14), (264, 15), (272, 16), (276, 16), (320, 17), (324, 18), (328, 15), (336, 8), (340, 8)]⟩
def bank492 : Array TriangleSevenLiftSeed := #[liftSeeds2[25]'(by decide), liftSeeds3[9]'(by decide), liftSeeds19[22]'(by decide), liftSeeds4[12]'(by decide), liftSeeds4[14]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds6[1]'(by decide), liftSeeds6[12]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds32[10]'(by decide), liftSeeds8[12]'(by decide), liftSeeds25[11]'(by decide), liftSeeds27[6]'(by decide), liftSeeds33[20]'(by decide), liftSeeds33[2]'(by decide), liftSeeds27[31]'(by decide), liftSeeds33[5]'(by decide)]
theorem checked492 : row492.checked bank492 = true := by decide +kernel

def row493 : ShortRow := ⟨36105830959, [3, 4, 5, 7, 8], false, [5434019316512, 5707687084553, 5709333430976, 5707687821848, 5854288577282, 5707697652272, 8008720524300, 7193249399553, 5707823481440, 8053311832836, 7906710340618, 5725439558528, 7908254082184], [519, 582], [(17, 0), (18, 1), (19, 0), (20, 2), (21, 0), (22, 1), (33, 3), (34, 4), (35, 3), (36, 5), (37, 3), (38, 4), (40, 6), (72, 7), (80, 8), (81, 0), (82, 1), (83, 0), (84, 8), (85, 0), (129, 9), (130, 10), (131, 10), (132, 11), (133, 11), (134, 11), (144, 12), (145, 0), (146, 1), (147, 0), (148, 11), (149, 0), (150, 1), (160, 13), (161, 3), (162, 13), (163, 3), (164, 13), (165, 3), (166, 13), (264, 14), (272, 15), (320, 16), (328, 14), (336, 8)]⟩
def bank493 : Array TriangleSevenLiftSeed := #[liftSeeds2[25]'(by decide), liftSeeds3[8]'(by decide), liftSeeds3[26]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds6[0]'(by decide), liftSeeds6[12]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds8[2]'(by decide), liftSeeds8[11]'(by decide), liftSeeds25[11]'(by decide), liftSeeds33[20]'(by decide), liftSeeds33[1]'(by decide), liftSeeds27[18]'(by decide)]
theorem checked493 : row493.checked bank493 = true := by decide +kernel

def row494 : ShortRow := ⟨36105830967, [0, 3, 5, 7, 8], false, [4994226144001, 7906710340618, 7906720908336, 7908356687040, 8008720524300, 7193249400066, 7906846737504, 7906711077912, 7924462814592, 5707687084553, 8053311833348, 7633042572576, 7908254082184], [519], [(3, 0), (5, 1), (17, 2), (19, 2), (21, 2), (33, 3), (34, 4), (35, 3), (36, 5), (37, 3), (38, 4), (40, 6), (65, 7), (67, 7), (69, 7), (72, 8), (81, 7), (83, 7), (85, 7), (129, 9), (130, 10), (131, 11), (132, 12), (133, 13), (134, 10), (144, 14), (145, 14), (146, 14), (147, 14), (148, 14), (149, 14), (150, 14), (160, 15), (161, 3), (162, 4), (163, 3), (164, 15), (165, 3), (166, 4), (264, 16), (272, 17), (320, 18), (328, 16), (336, 17)]⟩
def bank494 : Array TriangleSevenLiftSeed := #[liftSeeds12[2]'(by decide), liftSeeds14[7]'(by decide), liftSeeds2[25]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[7]'(by decide), liftSeeds0[3]'(by decide), liftSeeds0[5]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds7[25]'(by decide), liftSeeds7[29]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide), liftSeeds25[11]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds9[24]'(by decide)]
theorem checked494 : row494.checked bank494 = true := by decide +kernel

def row495 : ShortRow := ⟨36105830991, [8], true, [5434019316512, 5725439558528, 5854288577282, 8053311832836, 5707687084553, 5707687821848], [], [(256, 0), (257, 1), (264, 2), (272, 3), (273, 3), (320, 4), (321, 5), (328, 6), (336, 3), (337, 3)]⟩
def bank495 : Array TriangleSevenLiftSeed := #[liftSeeds8[28]'(by decide), liftSeeds26[20]'(by decide), liftSeeds33[21]'(by decide), liftSeeds33[1]'(by decide), liftSeeds9[30]'(by decide), liftSeeds33[4]'(by decide), liftSeeds6[0]'(by decide)]
theorem checked495 : row495.checked bank495 = true := by decide +kernel

def row496 : ShortRow := ⟨36105831207, [7], true, [7193249523072, 7193253455040, 7908254082184, 7195361092656], [519], [(128, 0), (129, 1), (130, 2), (131, 2), (132, 0), (133, 1), (134, 2), (144, 3), (145, 4), (146, 2), (147, 4), (148, 3), (149, 4), (150, 2), (160, 5), (161, 5), (162, 5), (163, 5), (164, 5), (165, 5), (166, 5)]⟩
def bank496 : Array TriangleSevenLiftSeed := #[liftSeeds32[7]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds8[12]'(by decide), liftSeeds2[25]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked496 : row496.checked bank496 = true := by decide +kernel

def row497 : ShortRow := ⟨35568829215, [5], true, [5434019316512, 7906720907824, 7906846736992, 7906710340105, 7906710340618, 7908254082184], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank497 : Array TriangleSevenLiftSeed := #[liftSeeds19[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[1]'(by decide), liftSeeds8[19]'(by decide)]
theorem checked497 : row497.checked bank497 = true := by decide +kernel

def row498 : ShortRow := ⟨35568829231, [5], true, [5434019316512, 7906720907824, 7906846736992, 7906710340105, 7906710340618, 7908254082184], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 4), (160, 5), (161, 1), (162, 2), (163, 1), (164, 5), (165, 1), (166, 2)]⟩
def bank498 : Array TriangleSevenLiftSeed := #[liftSeeds19[31]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds4[18]'(by decide), liftSeeds5[1]'(by decide), liftSeeds8[19]'(by decide)]
theorem checked498 : row498.checked bank498 = true := by decide +kernel

def row499 : ShortRow := ⟨35568829239, [5], true, [7193352004896, 7906720908336, 7906846737504, 7906710340105, 7906710340618, 7908254082184], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank499 : Array TriangleSevenLiftSeed := #[liftSeeds20[0]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds22[5]'(by decide), liftSeeds8[15]'(by decide)]
theorem checked499 : row499.checked bank499 = true := by decide +kernel

def row500 : ShortRow := ⟨35568829263, [8], true, [5434019316512, 5854288577282, 7339850892040, 7924462814080, 8053311832836], [], [(256, 0), (257, 1), (272, 2), (273, 2), (320, 3), (321, 4), (336, 2), (337, 2)]⟩
def bank500 : Array TriangleSevenLiftSeed := #[liftSeeds8[28]'(by decide), liftSeeds26[20]'(by decide), liftSeeds33[1]'(by decide), liftSeeds9[30]'(by decide), liftSeeds33[4]'(by decide)]
theorem checked500 : row500.checked bank500 = true := by decide +kernel

def row501 : ShortRow := ⟨35568829335, [5], true, [7906720785448, 7906720908336, 7906846737504, 4994226144001, 7924462814592, 8053311833348], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (160, 4), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2), (288, 5), (290, 2)]⟩
def bank501 : Array TriangleSevenLiftSeed := #[liftSeeds20[1]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds8[15]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked501 : row501.checked bank501 = true := by decide +kernel

def row502 : ShortRow := ⟨35568830999, [3, 5, 6, 7, 8], false, [4994226144001, 7906710340618, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906846737504, 7906711077912, 7924462814592, 7908254082184, 7906842559560], [519], [(12, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (65, 5), (66, 6), (67, 5), (68, 7), (69, 5), (70, 7), (80, 8), (81, 5), (82, 9), (83, 5), (84, 7), (85, 5), (86, 7), (129, 10), (130, 11), (131, 12), (132, 13), (133, 14), (134, 15), (144, 16), (145, 16), (146, 16), (147, 16), (148, 16), (149, 16), (150, 16), (160, 17), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2), (258, 18), (264, 19), (272, 20), (274, 20), (288, 21), (290, 2), (296, 19), (320, 22), (322, 18), (336, 20), (338, 20)]⟩
def bank502 : Array TriangleSevenLiftSeed := #[liftSeeds1[18]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds22[6]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[19]'(by decide), liftSeeds23[8]'(by decide), liftSeeds6[6]'(by decide), liftSeeds6[16]'(by decide), liftSeeds6[29]'(by decide), liftSeeds7[13]'(by decide), liftSeeds7[25]'(by decide), liftSeeds7[29]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds0[7]'(by decide), liftSeeds25[10]'(by decide), liftSeeds9[6]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds0[10]'(by decide), liftSeeds9[28]'(by decide)]
theorem checked502 : row502.checked bank502 = true := by decide +kernel

def row503 : ShortRow := ⟨35568831127, [0, 3, 5, 6, 8], false, [4994226144001, 7906710340618, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906846737504, 7906711077912, 7924462814592, 7906720785448, 7906842559560, 7908254082184], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (19, 4), (21, 5), (33, 6), (34, 7), (35, 6), (36, 8), (37, 6), (38, 7), (65, 9), (66, 10), (67, 9), (68, 11), (69, 9), (70, 11), (80, 12), (81, 9), (82, 13), (83, 9), (84, 11), (85, 9), (86, 11), (129, 14), (131, 15), (133, 16), (145, 17), (147, 17), (149, 17), (160, 18), (161, 6), (162, 7), (163, 6), (164, 8), (165, 6), (166, 7), (258, 19), (264, 20), (272, 21), (274, 21), (288, 22), (290, 7), (320, 23), (322, 19), (336, 21), (338, 21)]⟩
def bank503 : Array TriangleSevenLiftSeed := #[liftSeeds11[27]'(by decide), liftSeeds13[30]'(by decide), liftSeeds1[18]'(by decide), liftSeeds2[13]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds0[3]'(by decide), liftSeeds32[1]'(by decide), liftSeeds23[8]'(by decide), liftSeeds6[6]'(by decide), liftSeeds6[16]'(by decide), liftSeeds6[29]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide), liftSeeds25[10]'(by decide), liftSeeds9[6]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds0[10]'(by decide), liftSeeds9[25]'(by decide)]
theorem checked503 : row503.checked bank503 = true := by decide +kernel

def row504 : ShortRow := ⟨35568831255, [5], true, [7906720908336, 7906846737504, 4994226144001, 7906710340618, 7908254082184, 8053311833348, 7906710340105, 7924462814592, 7339850892552], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 0), (44, 3), (160, 4), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2), (288, 5), (290, 2)]⟩
def bank504 : Array TriangleSevenLiftSeed := #[liftSeeds20[2]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds25[10]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked504 : row504.checked bank504 = true := by decide +kernel

def row505 : ShortRow := ⟨35568831383, [5], true, [7906720785448, 7906720908336, 7906846737504, 4994226144001, 7924462814592, 8053311833348], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (160, 4), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2), (288, 5), (290, 2)]⟩
def bank505 : Array TriangleSevenLiftSeed := #[liftSeeds20[2]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds25[10]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked505 : row505.checked bank505 = true := by decide +kernel

def row506 : ShortRow := ⟨35568833047, [3, 4, 5, 6, 8], false, [4994226144001, 7906710340618, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906846737504, 7486451647760, 7908254082184, 7906711077912, 7924462814592, 7467156169992], [519], [(12, 0), (17, 1), (18, 2), (19, 3), (20, 4), (21, 5), (22, 6), (33, 7), (34, 8), (35, 7), (36, 9), (37, 7), (38, 8), (40, 10), (44, 9), (65, 11), (66, 12), (67, 11), (68, 13), (69, 11), (70, 13), (72, 14), (76, 13), (80, 15), (81, 11), (82, 16), (83, 11), (84, 13), (85, 11), (86, 13), (144, 17), (145, 17), (146, 17), (147, 17), (148, 17), (149, 17), (150, 17), (160, 18), (161, 7), (162, 8), (163, 7), (164, 9), (165, 7), (166, 8), (258, 19), (288, 20), (290, 8), (320, 21), (322, 19)]⟩
def bank506 : Array TriangleSevenLiftSeed := #[liftSeeds1[18]'(by decide), liftSeeds2[14]'(by decide), liftSeeds19[15]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[19]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds22[7]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[20]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[7]'(by decide), liftSeeds6[16]'(by decide), liftSeeds0[7]'(by decide), liftSeeds8[20]'(by decide), liftSeeds9[7]'(by decide), liftSeeds0[10]'(by decide), liftSeeds27[14]'(by decide)]
theorem checked506 : row506.checked bank506 = true := by decide +kernel

def row507 : ShortRow := ⟨35568833175, [0, 3, 4, 6, 8], false, [4994226144001, 7906710340618, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906846737504, 7486451647760, 7908254082184, 7906711077912, 7924462814592, 7486451524872, 7906720785448], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (18, 4), (19, 5), (20, 6), (21, 7), (22, 8), (33, 9), (35, 9), (37, 9), (65, 10), (66, 11), (67, 10), (68, 12), (69, 10), (70, 12), (72, 13), (76, 12), (80, 14), (81, 10), (82, 15), (83, 10), (84, 12), (85, 10), (86, 12), (129, 16), (131, 17), (133, 18), (144, 19), (145, 19), (146, 19), (147, 19), (148, 19), (149, 19), (150, 19), (161, 9), (163, 9), (165, 9), (258, 20), (288, 21), (290, 22), (320, 23), (322, 20)]⟩
def bank507 : Array TriangleSevenLiftSeed := #[liftSeeds12[3]'(by decide), liftSeeds14[8]'(by decide), liftSeeds1[18]'(by decide), liftSeeds2[14]'(by decide), liftSeeds19[15]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[19]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[20]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[7]'(by decide), liftSeeds6[16]'(by decide), liftSeeds6[30]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide), liftSeeds9[7]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide), liftSeeds9[25]'(by decide)]
theorem checked507 : row507.checked bank507 = true := by decide +kernel

def row508 : ShortRow := ⟨35568833303, [5], true, [7906720908336, 7906846737504, 4994226144001, 7906710340618, 7908254082184, 8053311833348, 7906710340105, 7924462814592, 7339850892552], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2), (288, 6), (290, 2)]⟩
def bank508 : Array TriangleSevenLiftSeed := #[liftSeeds20[3]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds22[7]'(by decide), liftSeeds8[15]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked508 : row508.checked bank508 = true := by decide +kernel

def row509 : ShortRow := ⟨35568835095, [0, 3, 5, 7, 8], false, [4994226144001, 7906710340618, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906846737504, 7486451647760, 7908254082184, 7906842559560, 7924462814592, 7467156169992, 7906711077912], [519, 550], [(3, 0), (5, 1), (12, 2), (17, 3), (19, 4), (21, 5), (33, 6), (34, 7), (35, 6), (36, 8), (37, 6), (40, 9), (44, 8), (65, 10), (67, 10), (69, 10), (81, 10), (83, 10), (85, 10), (129, 11), (130, 12), (131, 13), (132, 14), (133, 15), (134, 16), (144, 17), (145, 17), (146, 17), (147, 17), (148, 17), (149, 17), (150, 17), (160, 18), (161, 6), (162, 7), (163, 6), (164, 8), (165, 6), (258, 19), (288, 20), (290, 7), (320, 21), (322, 19)]⟩
def bank509 : Array TriangleSevenLiftSeed := #[liftSeeds28[25]'(by decide), liftSeeds29[9]'(by decide), liftSeeds1[18]'(by decide), liftSeeds2[14]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds22[6]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[30]'(by decide), liftSeeds7[13]'(by decide), liftSeeds7[25]'(by decide), liftSeeds7[29]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds0[7]'(by decide), liftSeeds25[10]'(by decide), liftSeeds9[6]'(by decide), liftSeeds0[10]'(by decide), liftSeeds9[28]'(by decide)]
theorem checked509 : row509.checked bank509 = true := by decide +kernel

def row510 : ShortRow := ⟨35568835223, [0, 3, 5, 7, 8], false, [4994226144001, 7906710340618, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906846737504, 7486451647760, 7908254082184, 7906842559560, 7924462814592, 7906720785448, 7906711077912, 7486451524872], [519, 550], [(3, 0), (5, 1), (12, 2), (17, 3), (19, 4), (21, 5), (33, 6), (34, 7), (35, 6), (36, 8), (37, 6), (65, 9), (67, 9), (69, 9), (81, 9), (83, 9), (85, 9), (129, 10), (130, 11), (131, 12), (132, 13), (133, 14), (134, 15), (144, 16), (145, 16), (146, 16), (147, 16), (148, 16), (149, 16), (150, 16), (160, 17), (161, 6), (162, 7), (163, 6), (164, 8), (165, 6), (258, 18), (288, 19), (290, 7), (320, 20), (322, 18)]⟩
def bank510 : Array TriangleSevenLiftSeed := #[liftSeeds11[27]'(by decide), liftSeeds13[30]'(by decide), liftSeeds1[18]'(by decide), liftSeeds2[14]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[30]'(by decide), liftSeeds7[13]'(by decide), liftSeeds7[25]'(by decide), liftSeeds7[29]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds0[7]'(by decide), liftSeeds25[10]'(by decide), liftSeeds9[6]'(by decide), liftSeeds0[10]'(by decide), liftSeeds9[25]'(by decide)]
theorem checked510 : row510.checked bank510 = true := by decide +kernel

def row511 : ShortRow := ⟨35568837143, [0, 4, 6, 7, 8], false, [4994226144001, 7906708374546, 7906846737504, 7908254082184, 8053311833348, 7906708374033, 7908356687040, 7906710340105, 7906711077912, 7906720908336, 7906710340618, 7924462814592, 7906844771408, 7908285539472], [519], [(3, 0), (5, 1), (20, 2), (33, 3), (35, 3), (37, 3), (65, 4), (66, 5), (67, 4), (68, 6), (69, 4), (70, 6), (72, 7), (76, 6), (129, 8), (130, 9), (131, 10), (132, 11), (133, 12), (134, 13), (160, 14), (161, 3), (162, 15), (163, 3), (164, 16), (165, 3), (166, 15), (258, 17), (264, 18), (272, 19), (288, 20), (290, 15), (296, 18), (320, 21), (322, 17), (328, 18)]⟩
def bank511 : Array TriangleSevenLiftSeed := #[liftSeeds12[5]'(by decide), liftSeeds14[10]'(by decide), liftSeeds3[19]'(by decide), liftSeeds0[1]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[21]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds7[0]'(by decide), liftSeeds7[15]'(by decide), liftSeeds7[25]'(by decide), liftSeeds7[29]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds8[20]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds9[8]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds0[10]'(by decide), liftSeeds9[29]'(by decide)]
theorem checked511 : row511.checked bank511 = true := by decide +kernel

def row512 : ShortRow := ⟨35568837271, [8], true, [5123075162881, 7924462814592, 8053311833348, 7906708374546, 7906720785448, 7906842682440, 7906846737504, 7906710340618, 7906711077912, 7906720908336, 7906844771408], [], [(256, 0), (258, 1), (264, 2), (272, 3), (288, 4), (290, 5), (320, 6), (322, 1)]⟩
def bank512 : Array TriangleSevenLiftSeed := #[liftSeeds25[20]'(by decide), liftSeeds9[8]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide), liftSeeds9[25]'(by decide)]
theorem checked512 : row512.checked bank512 = true := by decide +kernel

def row513 : ShortRow := ⟨35568839191, [8], true, [4994226144001, 7924462814592, 8053311833348, 7906708374546, 7906842559560, 7906720908336, 7906710340618, 7906846737504, 7906711077912, 7906844771408], [], [(256, 0), (258, 1), (264, 2), (272, 3), (288, 4), (290, 5), (296, 2), (320, 6), (322, 1)]⟩
def bank513 : Array TriangleSevenLiftSeed := #[liftSeeds25[21]'(by decide), liftSeeds9[6]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide), liftSeeds9[28]'(by decide)]
theorem checked513 : row513.checked bank513 = true := by decide +kernel

def row514 : ShortRow := ⟨35568841239, [7], true, [7908254082184, 7908285539472, 7908356687040, 7924462814592], [519], [(128, 0), (129, 1), (130, 2), (131, 3), (132, 4), (133, 5), (134, 6), (160, 7), (161, 8), (162, 9), (163, 8), (164, 10), (165, 8), (166, 9)]⟩
def bank514 : Array TriangleSevenLiftSeed := #[liftSeeds23[28]'(by decide), liftSeeds6[30]'(by decide), liftSeeds7[14]'(by decide), liftSeeds7[25]'(by decide), liftSeeds7[29]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds8[20]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide)]
theorem checked514 : row514.checked bank514 = true := by decide +kernel

def row515 : ShortRow := ⟨35568861719, [3, 4, 5, 6, 8], false, [4994226144001, 7906710340618, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906846737504, 7906711077912, 7924462814592, 7908254081672, 4994328748832], [519, 579], [(12, 0), (17, 1), (18, 2), (19, 3), (20, 4), (21, 5), (22, 6), (33, 7), (34, 8), (35, 7), (36, 9), (37, 7), (38, 8), (40, 10), (44, 9), (65, 11), (66, 12), (68, 13), (69, 11), (70, 13), (72, 14), (76, 13), (80, 15), (81, 11), (82, 16), (84, 13), (85, 11), (86, 13), (144, 17), (145, 17), (146, 17), (147, 17), (148, 17), (149, 17), (150, 17), (160, 18), (161, 7), (162, 8), (163, 7), (164, 9), (165, 7), (166, 8), (258, 19), (264, 20), (272, 21), (274, 21), (320, 22), (322, 19), (328, 20), (336, 21), (338, 21)]⟩
def bank515 : Array TriangleSevenLiftSeed := #[liftSeeds1[18]'(by decide), liftSeeds2[16]'(by decide), liftSeeds19[17]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[19]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds22[8]'(by decide), liftSeeds0[3]'(by decide), liftSeeds23[4]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[18]'(by decide), liftSeeds6[16]'(by decide), liftSeeds0[7]'(by decide), liftSeeds8[20]'(by decide), liftSeeds9[8]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds27[15]'(by decide)]
theorem checked515 : row515.checked bank515 = true := by decide +kernel

def row516 : ShortRow := ⟨35568861727, [2, 3, 5, 7, 8], false, [4994226144001, 7906710340618, 7906720907824, 7908356686528, 8053311832836, 7906710340105, 7906846736992, 7906711077400, 5854288577282, 7908254081672, 5434019316512, 7924462814080], [519], [(5, 0), (6, 1), (12, 2), (20, 3), (21, 4), (22, 5), (33, 6), (34, 7), (35, 6), (36, 8), (37, 6), (38, 7), (40, 9), (44, 8), (68, 10), (69, 11), (70, 10), (72, 12), (76, 10), (84, 10), (85, 11), (86, 10), (129, 13), (130, 14), (131, 15), (132, 16), (133, 17), (134, 18), (144, 19), (145, 19), (146, 19), (147, 19), (148, 19), (149, 19), (150, 19), (160, 20), (161, 6), (162, 7), (163, 6), (164, 8), (165, 6), (166, 7), (264, 21), (272, 22), (320, 23), (328, 21), (336, 22)]⟩
def bank516 : Array TriangleSevenLiftSeed := #[liftSeeds14[6]'(by decide), liftSeeds29[25]'(by decide), liftSeeds1[18]'(by decide), liftSeeds3[19]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[1]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[3]'(by decide), liftSeeds0[5]'(by decide), liftSeeds24[16]'(by decide), liftSeeds7[10]'(by decide), liftSeeds7[25]'(by decide), liftSeeds7[29]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds0[7]'(by decide), liftSeeds8[19]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds9[30]'(by decide)]
theorem checked516 : row516.checked bank516 = true := by decide +kernel

def row517 : ShortRow := ⟨35568861751, [0, 3, 5, 7, 8], false, [4994226144001, 7906710340618, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906846737504, 7906711077912, 7193249400066, 7908254081672, 4994328748832, 7924462814592], [519, 579], [(3, 0), (5, 1), (12, 2), (17, 3), (19, 4), (21, 5), (33, 6), (34, 7), (35, 6), (36, 8), (37, 6), (38, 7), (40, 9), (44, 8), (65, 10), (69, 10), (72, 11), (76, 12), (81, 10), (85, 10), (129, 13), (130, 14), (131, 15), (132, 16), (133, 17), (134, 18), (144, 19), (145, 19), (146, 19), (147, 19), (148, 19), (149, 19), (150, 19), (160, 20), (161, 6), (162, 7), (163, 6), (164, 8), (165, 6), (166, 7), (264, 21), (272, 22), (320, 23), (328, 21), (336, 22)]⟩
def bank517 : Array TriangleSevenLiftSeed := #[liftSeeds12[2]'(by decide), liftSeeds14[7]'(by decide), liftSeeds1[18]'(by decide), liftSeeds2[16]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds22[8]'(by decide), liftSeeds0[3]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide), liftSeeds6[26]'(by decide), liftSeeds7[11]'(by decide), liftSeeds7[25]'(by decide), liftSeeds7[29]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds0[7]'(by decide), liftSeeds8[13]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds9[24]'(by decide)]
theorem checked517 : row517.checked bank517 = true := by decide +kernel

def row518 : ShortRow := ⟨35568861847, [8], true, [4994226144001, 4994328748832, 7924462814592, 8053311833348, 7906710340618, 7906711077912], [], [(256, 0), (258, 1), (264, 2), (272, 3), (274, 3), (320, 4), (322, 1), (328, 2), (336, 3), (338, 3)]⟩
def bank518 : Array TriangleSevenLiftSeed := #[liftSeeds25[22]'(by decide), liftSeeds9[8]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds9[25]'(by decide)]
theorem checked518 : row518.checked bank518 = true := by decide +kernel

def row519 : ShortRow := ⟨35568861975, [0, 3, 5, 7, 8], false, [4994226144001, 7906710340618, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906846737504, 7906711077912, 7924462814592, 7908254081672, 4994328748832, 7339850892552], [519, 579], [(3, 0), (5, 1), (12, 2), (17, 3), (19, 4), (21, 5), (33, 6), (34, 7), (35, 6), (36, 8), (37, 6), (38, 7), (40, 9), (44, 8), (65, 10), (69, 10), (72, 11), (76, 12), (81, 10), (85, 10), (129, 13), (130, 14), (131, 15), (132, 16), (133, 17), (134, 18), (144, 19), (145, 19), (146, 19), (147, 19), (148, 19), (149, 19), (150, 19), (160, 20), (161, 6), (162, 7), (163, 6), (164, 8), (165, 6), (166, 7), (258, 21), (272, 22), (274, 22), (320, 23), (322, 21), (336, 22), (338, 22)]⟩
def bank519 : Array TriangleSevenLiftSeed := #[liftSeeds28[26]'(by decide), liftSeeds29[10]'(by decide), liftSeeds1[18]'(by decide), liftSeeds2[16]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds22[8]'(by decide), liftSeeds0[3]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide), liftSeeds7[0]'(by decide), liftSeeds7[12]'(by decide), liftSeeds7[25]'(by decide), liftSeeds7[29]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds0[7]'(by decide), liftSeeds8[15]'(by decide), liftSeeds9[8]'(by decide), liftSeeds32[30]'(by decide), liftSeeds9[26]'(by decide)]
theorem checked519 : row519.checked bank519 = true := by decide +kernel

def row520 : ShortRow := ⟨35568861983, [5], true, [5434019316512, 7906720907824, 7906846736992, 7906710340105, 7906710340618, 7908254081672], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank520 : Array TriangleSevenLiftSeed := #[liftSeeds19[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[1]'(by decide), liftSeeds8[19]'(by decide)]
theorem checked520 : row520.checked bank520 = true := by decide +kernel

def row521 : ShortRow := ⟨36105896487, [3, 4, 5, 7, 8], false, [5707620237857, 7193249400066, 7193253455040, 7235626411032, 8008720524300, 7195361092656, 7193249399553, 7210366215312, 7193347826784, 7906710340618, 7193249523072, 8025833284644, 5707687084553, 7906643493922], [519], [(17, 0), (18, 1), (19, 0), (20, 2), (21, 0), (22, 1), (40, 3), (72, 4), (80, 5), (81, 0), (82, 5), (83, 0), (84, 5), (85, 0), (86, 5), (129, 6), (130, 7), (131, 7), (132, 8), (133, 6), (134, 7), (136, 9), (160, 10), (168, 10), (260, 11), (264, 12), (272, 13), (276, 13), (288, 14), (296, 3), (320, 15), (324, 16), (328, 12), (336, 5), (340, 5)]⟩
def bank521 : Array TriangleSevenLiftSeed := #[liftSeeds2[25]'(by decide), liftSeeds3[9]'(by decide), liftSeeds19[23]'(by decide), liftSeeds5[7]'(by decide), liftSeeds6[1]'(by decide), liftSeeds6[12]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds25[5]'(by decide), liftSeeds32[16]'(by decide), liftSeeds25[11]'(by decide), liftSeeds27[7]'(by decide), liftSeeds33[20]'(by decide), liftSeeds33[2]'(by decide), liftSeeds9[23]'(by decide), liftSeeds28[1]'(by decide), liftSeeds33[5]'(by decide)]
theorem checked521 : row521.checked bank521 = true := by decide +kernel

def row522 : ShortRow := ⟨36105896495, [0, 1, 4, 5, 7], false, [5707620237857, 5707687821848, 5709333430976, 5854288577282, 8025833284644, 5707687084553, 5709266584208, 7193249399553, 5707823481440, 7906710340618, 5725439558528, 5707697652272, 7906643493922, 8053311832836, 8008720524300], [519], [(3, 0), (5, 1), (6, 2), (17, 3), (18, 4), (19, 3), (20, 5), (21, 3), (22, 4), (40, 6), (65, 7), (66, 8), (67, 8), (69, 7), (70, 8), (80, 9), (81, 3), (82, 4), (83, 3), (84, 9), (85, 3), (86, 4), (129, 10), (130, 11), (131, 11), (132, 12), (133, 12), (134, 12), (136, 13), (160, 14), (168, 14), (272, 15), (288, 16), (296, 16), (336, 9)]⟩
def bank522 : Array TriangleSevenLiftSeed := #[liftSeeds13[5]'(by decide), liftSeeds15[12]'(by decide), liftSeeds29[31]'(by decide), liftSeeds2[25]'(by decide), liftSeeds3[8]'(by decide), liftSeeds3[26]'(by decide), liftSeeds5[7]'(by decide), liftSeeds5[15]'(by decide), liftSeeds5[16]'(by decide), liftSeeds6[12]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds8[2]'(by decide), liftSeeds32[17]'(by decide), liftSeeds25[11]'(by decide), liftSeeds33[1]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked522 : row522.checked bank522 = true := by decide +kernel

def row523 : ShortRow := ⟨36105896503, [0, 3, 4, 5, 7], false, [4994226144001, 7906643493922, 7906711077912, 7908356687040, 8008720524300, 7906720908336, 7924462814592, 5707620237857, 7906710340618, 7908289840272, 7906846737504, 8053311833348, 5707687084553, 7193249400066, 8025833284644], [519], [(3, 0), (5, 1), (17, 2), (18, 3), (19, 2), (20, 4), (21, 2), (22, 5), (40, 6), (65, 7), (67, 7), (69, 7), (72, 8), (80, 9), (81, 7), (82, 9), (83, 7), (84, 10), (85, 7), (86, 10), (129, 11), (130, 12), (131, 13), (132, 14), (133, 15), (134, 12), (136, 16), (160, 17), (168, 17), (264, 18), (272, 19), (288, 20), (296, 18), (328, 18), (336, 19)]⟩
def bank523 : Array TriangleSevenLiftSeed := #[liftSeeds29[4]'(by decide), liftSeeds29[19]'(by decide), liftSeeds2[25]'(by decide), liftSeeds3[9]'(by decide), liftSeeds19[20]'(by decide), liftSeeds3[30]'(by decide), liftSeeds5[7]'(by decide), liftSeeds0[3]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[12]'(by decide), liftSeeds23[8]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds7[25]'(by decide), liftSeeds25[4]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds25[11]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked523 : row523.checked bank523 = true := by decide +kernel

def row524 : ShortRow := ⟨36105897487, [0, 3, 4, 5, 6, 8], false, [5707620237857, 5707687821848, 5709333430976, 5854288577282, 8008720524300, 5707697652272, 8053311832836, 5709266584208, 5707687084553, 7906643493922, 5707819303496, 5725439558528, 5707823481440, 7906710340618, 8025833284644], [519], [(3, 0), (5, 1), (17, 2), (18, 3), (19, 3), (20, 4), (21, 4), (22, 3), (40, 5), (65, 6), (66, 7), (67, 7), (68, 8), (69, 8), (70, 7), (80, 9), (81, 10), (82, 3), (83, 3), (84, 8), (85, 8), (86, 3), (129, 11), (131, 12), (133, 13), (136, 14), (160, 15), (168, 14), (257, 16), (264, 17), (272, 18), (273, 18), (288, 19), (296, 19), (320, 20), (321, 21), (336, 18), (337, 18)]⟩
def bank524 : Array TriangleSevenLiftSeed := #[liftSeeds12[28]'(by decide), liftSeeds15[4]'(by decide), liftSeeds19[7]'(by decide), liftSeeds3[8]'(by decide), liftSeeds3[26]'(by decide), liftSeeds22[16]'(by decide), liftSeeds31[30]'(by decide), liftSeeds5[16]'(by decide), liftSeeds23[9]'(by decide), liftSeeds23[20]'(by decide), liftSeeds23[27]'(by decide), liftSeeds24[18]'(by decide), liftSeeds7[20]'(by decide), liftSeeds8[2]'(by decide), liftSeeds32[17]'(by decide), liftSeeds25[13]'(by decide), liftSeeds26[21]'(by decide), liftSeeds9[18]'(by decide), liftSeeds33[1]'(by decide), liftSeeds9[22]'(by decide), liftSeeds27[21]'(by decide), liftSeeds33[4]'(by decide)]
theorem checked524 : row524.checked bank524 = true := by decide +kernel

def row525 : ShortRow := ⟨36105900583, [3, 4, 5, 6, 7, 8], false, [5707620237857, 7467053565186, 7467057620160, 7470171890712, 8008720524300, 7484170380432, 7193347826784, 7467053564673, 8025833284644, 7906710340618, 7467053688192, 5707687084553, 7510437209136, 7467151991880, 7906643493922], [519], [(17, 0), (18, 1), (19, 0), (20, 2), (21, 0), (22, 1), (40, 3), (65, 4), (66, 5), (67, 4), (68, 6), (69, 4), (70, 5), (80, 7), (81, 0), (82, 7), (83, 0), (84, 7), (85, 0), (86, 7), (129, 8), (130, 9), (131, 9), (132, 10), (133, 8), (134, 9), (136, 11), (160, 12), (168, 12), (260, 13), (264, 14), (272, 15), (276, 15), (288, 16), (296, 3), (320, 17), (324, 18), (336, 7), (340, 7)]⟩
def bank525 : Array TriangleSevenLiftSeed := #[liftSeeds2[25]'(by decide), liftSeeds3[9]'(by decide), liftSeeds19[23]'(by decide), liftSeeds5[7]'(by decide), liftSeeds5[15]'(by decide), liftSeeds23[7]'(by decide), liftSeeds32[3]'(by decide), liftSeeds6[12]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds25[1]'(by decide), liftSeeds32[16]'(by decide), liftSeeds25[11]'(by decide), liftSeeds27[4]'(by decide), liftSeeds33[20]'(by decide), liftSeeds33[2]'(by decide), liftSeeds9[23]'(by decide), liftSeeds27[25]'(by decide), liftSeeds33[5]'(by decide)]
theorem checked525 : row525.checked bank525 = true := by decide +kernel

def row526 : ShortRow := ⟨36105904655, [3], true, [5707687084553, 5707687821848, 7906710340618, 8008720524300, 5725439558528, 5709333430976], [616], [(8, 0), (40, 0), (72, 1), (136, 2), (168, 2), (264, 3), (296, 4), (328, 1)]⟩
def bank526 : Array TriangleSevenLiftSeed := #[liftSeeds17[10]'(by decide), liftSeeds6[0]'(by decide), liftSeeds32[17]'(by decide), liftSeeds9[18]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked526 : row526.checked bank526 = true := by decide +kernel

def row527 : ShortRow := ⟨36105904679, [5], true, [5707620237857, 7193347826784, 7195361092656, 7906643493922, 8025833284644, 7193249523072], [], [(32, 0), (40, 1), (160, 2), (168, 2), (288, 3), (296, 1)]⟩
def bank527 : Array TriangleSevenLiftSeed := #[liftSeeds20[27]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide), liftSeeds9[23]'(by decide)]
theorem checked527 : row527.checked bank527 = true := by decide +kernel

def row528 : ShortRow := ⟨36105904687, [5], true, [5707620237857, 5707697652272, 5707823481440, 7906643493922, 8025833284644, 5725439558528], [], [(32, 0), (40, 1), (160, 2), (168, 2), (288, 3), (296, 3)]⟩
def bank528 : Array TriangleSevenLiftSeed := #[liftSeeds20[27]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked528 : row528.checked bank528 = true := by decide +kernel

def row529 : ShortRow := ⟨36105904695, [5], true, [5707620237857, 7906643493922, 7906720908336, 7906846737504, 8025833284644, 7924462814592], [], [(32, 0), (40, 1), (160, 2), (168, 2), (288, 3), (296, 4)]⟩
def bank529 : Array TriangleSevenLiftSeed := #[liftSeeds20[27]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide), liftSeeds0[10]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked529 : row529.checked bank529 = true := by decide +kernel

def row530 : ShortRow := ⟨36105905679, [3], true, [5707687084553, 5707687821848, 5707819303496, 7906710340618, 8008720524300, 5725439558528], [], [(8, 0), (40, 0), (136, 1), (168, 1), (264, 0), (296, 2)]⟩
def bank530 : Array TriangleSevenLiftSeed := #[liftSeeds17[10]'(by decide), liftSeeds32[17]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked530 : row530.checked bank530 = true := by decide +kernel

def row531 : ShortRow := ⟨36105908775, [3], true, [5707687084553, 7467151991880, 7470171890712, 7906710340618, 8008720524300, 7467053688192], [], [(8, 0), (40, 1), (136, 2), (168, 3), (264, 4), (296, 1)]⟩
def bank531 : Array TriangleSevenLiftSeed := #[liftSeeds30[13]'(by decide), liftSeeds5[7]'(by decide), liftSeeds32[16]'(by decide), liftSeeds25[11]'(by decide), liftSeeds33[20]'(by decide)]
theorem checked531 : row531.checked bank531 = true := by decide +kernel

def row532 : ShortRow := ⟨36105929231, [8], true, [5725439558528, 5854288577282, 8053311832836, 5707620237857, 5707687821848, 5707823481440, 5707687084553, 5707697652272], [], [(256, 0), (257, 0), (264, 1), (272, 2), (273, 2), (288, 3), (296, 3), (320, 0), (321, 4), (328, 5), (336, 2), (337, 2)]⟩
def bank532 : Array TriangleSevenLiftSeed := #[liftSeeds26[4]'(by decide), liftSeeds9[18]'(by decide), liftSeeds33[1]'(by decide), liftSeeds9[22]'(by decide), liftSeeds33[4]'(by decide), liftSeeds6[0]'(by decide)]
theorem checked532 : row532.checked bank532 = true := by decide +kernel

def row533 : ShortRow := ⟨36106158607, [1], true, [5854288577282, 7906710340618, 5707697652272, 5709333430976, 5707823481440, 5709301973664], [519], [(2, 0), (3, 0), (6, 0), (18, 1), (19, 1), (22, 1), (34, 2), (35, 3), (38, 2), (66, 4), (67, 4), (70, 4), (82, 1), (83, 1), (86, 1), (130, 5), (131, 5), (134, 6), (146, 1), (147, 1), (150, 1)]⟩
def bank533 : Array TriangleSevenLiftSeed := #[liftSeeds1[1]'(by decide), liftSeeds3[8]'(by decide), liftSeeds4[13]'(by decide), liftSeeds21[27]'(by decide), liftSeeds5[16]'(by decide), liftSeeds7[20]'(by decide), liftSeeds8[2]'(by decide)]
theorem checked533 : row533.checked bank533 = true := by decide +kernel

def row534 : ShortRow := ⟨36106158631, [0], true, [5707687084553, 7193249399553, 7193253455040, 7195361092656, 7193347826784, 7193756771488], [519], [(1, 0), (3, 0), (5, 0), (17, 1), (19, 1), (21, 1), (33, 2), (35, 2), (37, 3), (65, 4), (67, 4), (69, 4), (81, 1), (83, 1), (85, 1), (129, 5), (131, 6), (133, 5), (145, 1), (147, 1), (149, 1)]⟩
def bank534 : Array TriangleSevenLiftSeed := #[liftSeeds0[25]'(by decide), liftSeeds2[25]'(by decide), liftSeeds4[12]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[15]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide)]
theorem checked534 : row534.checked bank534 = true := by decide +kernel

def row535 : ShortRow := ⟨36106158639, [0], true, [5707687084553, 7193249399553, 5707697652272, 5709333430976, 5707823481440, 5709301973664], [519], [(1, 0), (3, 0), (5, 0), (17, 1), (19, 1), (21, 1), (33, 2), (35, 2), (37, 2), (65, 3), (67, 4), (69, 3), (81, 1), (83, 1), (85, 1), (129, 5), (131, 6), (133, 7), (145, 1), (147, 1), (149, 1)]⟩
def bank535 : Array TriangleSevenLiftSeed := #[liftSeeds0[25]'(by decide), liftSeeds2[25]'(by decide), liftSeeds21[27]'(by decide), liftSeeds5[15]'(by decide), liftSeeds5[16]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds8[2]'(by decide)]
theorem checked535 : row535.checked bank535 = true := by decide +kernel

def row536 : ShortRow := ⟨36106158647, [0], true, [4994226144001, 5707687084553, 7906720908336, 7908356687040, 7906846737504, 7908325229728], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 3), (21, 3), (33, 4), (35, 4), (37, 4), (65, 5), (67, 5), (69, 5), (81, 5), (83, 5), (85, 5), (129, 6), (131, 7), (133, 8), (145, 9), (147, 9), (149, 9)]⟩
def bank536 : Array TriangleSevenLiftSeed := #[liftSeeds0[25]'(by decide), liftSeeds1[2]'(by decide), liftSeeds1[5]'(by decide), liftSeeds2[25]'(by decide), liftSeeds0[1]'(by decide), liftSeeds0[3]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked536 : row536.checked bank536 = true := by decide +kernel

def row537 : ShortRow := ⟨36106158671, [1], true, [5854288577282, 7906710340618, 5707697652272, 5709333430976, 5707823481440, 5709301973664], [519], [(2, 0), (3, 1), (6, 2), (18, 3), (19, 3), (22, 3), (34, 4), (35, 5), (38, 4), (66, 6), (67, 6), (70, 6), (82, 3), (83, 3), (86, 3), (130, 7), (131, 7), (134, 8), (146, 3), (147, 3), (150, 3)]⟩
def bank537 : Array TriangleSevenLiftSeed := #[liftSeeds1[1]'(by decide), liftSeeds12[26]'(by decide), liftSeeds16[18]'(by decide), liftSeeds3[8]'(by decide), liftSeeds4[13]'(by decide), liftSeeds21[27]'(by decide), liftSeeds5[16]'(by decide), liftSeeds7[20]'(by decide), liftSeeds8[2]'(by decide)]
theorem checked537 : row537.checked bank537 = true := by decide +kernel

def row538 : ShortRow := ⟨36106158887, [0], true, [5707687084553, 7193249399553, 7193253455040, 7195361092656, 7193347826784, 7193756771488], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 3), (21, 3), (33, 4), (35, 4), (37, 5), (65, 6), (67, 6), (69, 6), (81, 3), (83, 3), (85, 3), (129, 7), (131, 8), (133, 7), (145, 3), (147, 3), (149, 3)]⟩
def bank538 : Array TriangleSevenLiftSeed := #[liftSeeds0[25]'(by decide), liftSeeds12[27]'(by decide), liftSeeds15[3]'(by decide), liftSeeds2[25]'(by decide), liftSeeds4[12]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[15]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide)]
theorem checked538 : row538.checked bank538 = true := by decide +kernel

def row539 : ShortRow := ⟨36106191375, [1], true, [5854288577282, 7906710340618, 5707697652272, 5709333430976, 5707823481440, 5709301973664], [519], [(2, 0), (3, 0), (6, 0), (18, 1), (19, 1), (22, 1), (34, 2), (35, 3), (38, 2), (66, 4), (67, 4), (70, 4), (82, 1), (83, 1), (86, 1), (130, 5), (131, 5), (134, 6), (146, 1), (147, 1), (150, 1)]⟩
def bank539 : Array TriangleSevenLiftSeed := #[liftSeeds1[1]'(by decide), liftSeeds3[8]'(by decide), liftSeeds4[13]'(by decide), liftSeeds21[27]'(by decide), liftSeeds5[16]'(by decide), liftSeeds7[20]'(by decide), liftSeeds8[2]'(by decide)]
theorem checked539 : row539.checked bank539 = true := by decide +kernel

def row540 : ShortRow := ⟨36106191399, [3], true, [5707687084553, 5709230826120, 7235626411032, 7236129727528, 7906710340618, 8008720524300], [], [(8, 0), (72, 1), (264, 2), (328, 2)]⟩
def bank540 : Array TriangleSevenLiftSeed := #[liftSeeds17[11]'(by decide), liftSeeds6[1]'(by decide), liftSeeds33[20]'(by decide)]
theorem checked540 : row540.checked bank540 = true := by decide +kernel

def row541 : ShortRow := ⟨36106289679, [3], true, [5707656364584, 5707687084553, 5707687821848, 7613522715784, 7906710340618, 8008720524300], [], [(8, 0), (72, 1), (264, 2), (328, 1)]⟩
def bank541 : Array TriangleSevenLiftSeed := #[liftSeeds17[12]'(by decide), liftSeeds6[0]'(by decide), liftSeeds9[18]'(by decide)]
theorem checked541 : row541.checked bank541 = true := by decide +kernel

def row542 : ShortRow := ⟨36106289687, [3], true, [5707687084553, 7613522715784, 7906679620648, 7906710340618, 7906711077912, 8008720524300], [], [(8, 0), (72, 1), (264, 2), (328, 2)]⟩
def bank542 : Array TriangleSevenLiftSeed := #[liftSeeds17[13]'(by decide), liftSeeds0[5]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked542 : row542.checked bank542 = true := by decide +kernel

def row543 : ShortRow := ⟨36106289703, [0], true, [5707687084553, 7193249399553, 7193253455040, 7195361092656, 7193347826784, 7193756771488], [519], [(1, 0), (3, 0), (5, 0), (17, 1), (19, 1), (21, 1), (33, 2), (35, 2), (37, 3), (65, 4), (67, 4), (69, 4), (81, 1), (83, 1), (85, 1), (129, 5), (131, 6), (133, 5), (145, 1), (147, 1), (149, 1)]⟩
def bank543 : Array TriangleSevenLiftSeed := #[liftSeeds0[25]'(by decide), liftSeeds2[25]'(by decide), liftSeeds4[12]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[15]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide)]
theorem checked543 : row543.checked bank543 = true := by decide +kernel

def row544 : ShortRow := ⟨36106322447, [3], true, [5707656364584, 5707687084553, 5707687821848, 5709230826120, 7906710340618, 8008720524300], [], [(8, 0), (72, 1), (264, 0), (328, 1)]⟩
def bank544 : Array TriangleSevenLiftSeed := #[liftSeeds17[12]'(by decide), liftSeeds6[0]'(by decide)]
theorem checked544 : row544.checked bank544 = true := by decide +kernel

def row545 : ShortRow := ⟨36106322455, [3], true, [5707687084553, 5709230826120, 7906679620648, 7906710340618, 7906711077912, 8008720524300], [], [(8, 0), (72, 1), (264, 2), (328, 2)]⟩
def bank545 : Array TriangleSevenLiftSeed := #[liftSeeds17[1]'(by decide), liftSeeds0[5]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked545 : row545.checked bank545 = true := by decide +kernel

def row546 : ShortRow := ⟨36106322471, [3], true, [5707687084553, 5709230826120, 7235626411032, 7236129727528, 7906710340618, 8008720524300], [], [(8, 0), (72, 1), (264, 2), (328, 2)]⟩
def bank546 : Array TriangleSevenLiftSeed := #[liftSeeds17[11]'(by decide), liftSeeds6[1]'(by decide), liftSeeds33[20]'(by decide)]
theorem checked546 : row546.checked bank546 = true := by decide +kernel

def row547 : ShortRow := ⟨36106355215, [3], true, [5707656364584, 5707687084553, 5707687821848, 7906710340618, 7908254082184, 8008720524300], [], [(8, 0), (72, 1), (264, 0), (328, 1)]⟩
def bank547 : Array TriangleSevenLiftSeed := #[liftSeeds1[7]'(by decide), liftSeeds6[0]'(by decide)]
theorem checked547 : row547.checked bank547 = true := by decide +kernel

def row548 : ShortRow := ⟨36106355239, [3], true, [5707687084553, 7235626411032, 7236129727528, 7906710340618, 7908254082184, 8008720524300], [], [(8, 0), (72, 1), (264, 2), (328, 2)]⟩
def bank548 : Array TriangleSevenLiftSeed := #[liftSeeds30[14]'(by decide), liftSeeds6[1]'(by decide), liftSeeds33[20]'(by decide)]
theorem checked548 : row548.checked bank548 = true := by decide +kernel

def row549 : ShortRow := ⟨36106420751, [8], true, [5725439558528, 5854288577282, 8053311832836, 5707620237857, 5707687821848, 5707823481440, 5707687084553, 5707656364584, 5707697652272], [], [(256, 0), (257, 0), (264, 1), (272, 2), (273, 2), (288, 3), (320, 0), (321, 4), (328, 5), (336, 2), (337, 2)]⟩
def bank549 : Array TriangleSevenLiftSeed := #[liftSeeds26[5]'(by decide), liftSeeds9[18]'(by decide), liftSeeds33[1]'(by decide), liftSeeds9[22]'(by decide), liftSeeds33[4]'(by decide), liftSeeds6[0]'(by decide)]
theorem checked549 : row549.checked bank549 = true := by decide +kernel

def row550 : ShortRow := ⟨36107731495, [5], true, [7193347826784, 7195361092656, 5707687084553, 7193249400066, 7193249523072, 8008720524300, 7193249399553, 7906710340618, 5723225260808], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 3), (38, 3), (40, 4), (160, 5), (161, 5), (162, 5), (163, 5), (164, 5), (165, 5), (166, 5), (168, 5), (288, 6), (292, 3)]⟩
def bank550 : Array TriangleSevenLiftSeed := #[liftSeeds4[4]'(by decide), liftSeeds4[12]'(by decide), liftSeeds4[14]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide), liftSeeds9[23]'(by decide)]
theorem checked550 : row550.checked bank550 = true := by decide +kernel

def row551 : ShortRow := ⟨36107731503, [5], true, [5707697652272, 5707823481440, 5707687084553, 5725439558528, 5854288577282, 8008720524300, 7193249399553, 7906710340618, 5723225260808, 8053311832836], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 5), (163, 1), (164, 5), (165, 1), (166, 5), (168, 5), (288, 6)]⟩
def bank551 : Array TriangleSevenLiftSeed := #[liftSeeds4[4]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked551 : row551.checked bank551 = true := by decide +kernel

def row552 : ShortRow := ⟨36107731511, [5], true, [7906720908336, 7906846737504, 4994226144001, 7906710340618, 7924462814592, 8008720524300, 5707687084553, 7193249400066, 5723225260808, 8053311833348], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 2), (163, 1), (164, 5), (165, 1), (166, 2), (168, 5), (288, 6)]⟩
def bank552 : Array TriangleSevenLiftSeed := #[liftSeeds4[2]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked552 : row552.checked bank552 = true := by decide +kernel

def row553 : ShortRow := ⟨36107731535, [1, 3, 5, 6, 8], false, [5707687084553, 5707697652272, 5709333430976, 5854288577282, 8008720524300, 8053311832836, 5707823481440, 5707687821848, 5725439558528, 5707697529384, 7906710340618, 5723225260808], [519], [(3, 0), (6, 1), (18, 2), (19, 2), (22, 2), (33, 3), (34, 4), (35, 3), (36, 5), (37, 3), (38, 4), (65, 6), (66, 7), (67, 7), (68, 8), (69, 8), (70, 7), (72, 9), (80, 10), (81, 11), (82, 2), (83, 2), (84, 8), (85, 8), (86, 2), (130, 12), (131, 12), (134, 13), (136, 14), (146, 2), (147, 2), (150, 2), (160, 15), (161, 3), (162, 4), (163, 3), (164, 13), (165, 3), (166, 4), (257, 16), (272, 17), (273, 17), (288, 18), (289, 3), (320, 19), (321, 20), (336, 17), (337, 17)]⟩
def bank553 : Array TriangleSevenLiftSeed := #[liftSeeds12[26]'(by decide), liftSeeds16[18]'(by decide), liftSeeds3[8]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds4[26]'(by decide), liftSeeds31[31]'(by decide), liftSeeds5[16]'(by decide), liftSeeds23[9]'(by decide), liftSeeds6[0]'(by decide), liftSeeds23[19]'(by decide), liftSeeds23[27]'(by decide), liftSeeds7[20]'(by decide), liftSeeds8[2]'(by decide), liftSeeds32[17]'(by decide), liftSeeds25[12]'(by decide), liftSeeds26[20]'(by decide), liftSeeds33[1]'(by decide), liftSeeds9[22]'(by decide), liftSeeds27[19]'(by decide), liftSeeds33[4]'(by decide)]
theorem checked553 : row553.checked bank553 = true := by decide +kernel

def row554 : ShortRow := ⟨36107732495, [1, 2, 3, 5, 6, 7], false, [5707687084553, 5707697652272, 5709333430976, 5854288577282, 8008720524300, 8053311832836, 5707823481440, 5707687821848, 5725439558528, 7906710340618, 5723225260808, 5707819303496], [519], [(3, 0), (5, 1), (6, 2), (18, 3), (19, 3), (20, 4), (21, 4), (22, 3), (33, 5), (34, 6), (35, 5), (36, 7), (37, 5), (38, 6), (40, 8), (65, 9), (66, 10), (67, 10), (68, 11), (69, 11), (70, 10), (80, 12), (81, 13), (82, 3), (83, 3), (84, 11), (85, 11), (86, 3), (129, 14), (130, 15), (131, 15), (132, 16), (133, 16), (134, 16), (136, 17), (144, 18), (145, 18), (146, 3), (147, 3), (148, 16), (149, 16), (150, 3), (160, 19), (161, 5), (162, 6), (163, 5), (164, 16), (165, 5), (166, 6), (168, 17), (288, 20), (289, 5), (320, 21), (321, 22), (336, 23), (337, 23)]⟩
def bank554 : Array TriangleSevenLiftSeed := #[liftSeeds12[28]'(by decide), liftSeeds15[4]'(by decide), liftSeeds30[0]'(by decide), liftSeeds3[8]'(by decide), liftSeeds3[26]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds4[26]'(by decide), liftSeeds22[17]'(by decide), liftSeeds31[30]'(by decide), liftSeeds5[16]'(by decide), liftSeeds23[9]'(by decide), liftSeeds23[20]'(by decide), liftSeeds23[27]'(by decide), liftSeeds24[18]'(by decide), liftSeeds7[20]'(by decide), liftSeeds8[2]'(by decide), liftSeeds32[17]'(by decide), liftSeeds8[11]'(by decide), liftSeeds25[13]'(by decide), liftSeeds9[22]'(by decide), liftSeeds27[21]'(by decide), liftSeeds33[4]'(by decide), liftSeeds33[1]'(by decide)]
theorem checked554 : row554.checked bank554 = true := by decide +kernel

def row555 : ShortRow := ⟨36107732559, [1], true, [5854288577282, 7906710340618, 5707697652272, 5709333430976, 5707823481440], [519], [(2, 0), (3, 1), (6, 2), (18, 3), (19, 3), (22, 3), (34, 4), (35, 5), (38, 4), (66, 6), (67, 6), (70, 6), (82, 3), (83, 3), (86, 3), (130, 7), (131, 7), (134, 8), (146, 3), (147, 3), (150, 3), (162, 4), (163, 5), (166, 4)]⟩
def bank555 : Array TriangleSevenLiftSeed := #[liftSeeds28[22]'(by decide), liftSeeds12[26]'(by decide), liftSeeds16[18]'(by decide), liftSeeds3[8]'(by decide), liftSeeds4[13]'(by decide), liftSeeds21[27]'(by decide), liftSeeds5[16]'(by decide), liftSeeds7[20]'(by decide), liftSeeds8[2]'(by decide)]
theorem checked555 : row555.checked bank555 = true := by decide +kernel

def row556 : ShortRow := ⟨36107764263, [5], true, [7193347826784, 7193352004384, 7195361092656, 5707687084553, 5709230826120, 7906710340618, 8008720524300], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 3), (38, 3), (40, 4), (160, 5), (161, 5), (162, 5), (163, 5), (164, 5), (165, 5), (166, 5)]⟩
def bank556 : Array TriangleSevenLiftSeed := #[liftSeeds4[4]'(by decide), liftSeeds4[12]'(by decide), liftSeeds4[14]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked556 : row556.checked bank556 = true := by decide +kernel

def row557 : ShortRow := ⟨36107764271, [5], true, [5707697652272, 5707823481440, 7193352004384, 5707687084553, 5709230826120, 7906710340618, 8008720524300], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 5), (163, 1), (164, 5), (165, 1), (166, 5)]⟩
def bank557 : Array TriangleSevenLiftSeed := #[liftSeeds4[4]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked557 : row557.checked bank557 = true := by decide +kernel

def row558 : ShortRow := ⟨36107764279, [5], true, [4994328748832, 7906720908336, 7906846737504, 5707687084553, 5709230826120, 7906710340618, 8008720524300], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 2), (163, 1), (164, 5), (165, 1), (166, 2)]⟩
def bank558 : Array TriangleSevenLiftSeed := #[liftSeeds4[2]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked558 : row558.checked bank558 = true := by decide +kernel

def row559 : ShortRow := ⟨36107764303, [1], true, [5854288577282, 7906710340618, 5707697652272, 5709333430976, 5707823481440], [519], [(2, 0), (3, 1), (6, 2), (18, 3), (19, 3), (22, 3), (34, 4), (35, 5), (38, 4), (66, 6), (67, 6), (70, 6), (82, 3), (83, 3), (86, 3), (130, 7), (131, 7), (134, 8), (146, 3), (147, 3), (150, 3), (162, 4), (163, 5), (166, 4)]⟩
def bank559 : Array TriangleSevenLiftSeed := #[liftSeeds11[6]'(by decide), liftSeeds12[26]'(by decide), liftSeeds16[18]'(by decide), liftSeeds3[8]'(by decide), liftSeeds4[13]'(by decide), liftSeeds21[27]'(by decide), liftSeeds5[16]'(by decide), liftSeeds7[20]'(by decide), liftSeeds8[2]'(by decide)]
theorem checked559 : row559.checked bank559 = true := by decide +kernel

def row560 : ShortRow := ⟨36107765263, [8], true, [5723225260808, 5725439558528, 5854288577282, 8053311832836, 5707697652272, 5707823481440], [], [(256, 0), (257, 1), (272, 2), (273, 2), (288, 3), (289, 4), (320, 5), (321, 6), (336, 2), (337, 2)]⟩
def bank560 : Array TriangleSevenLiftSeed := #[liftSeeds32[21]'(by decide), liftSeeds26[21]'(by decide), liftSeeds33[1]'(by decide), liftSeeds9[22]'(by decide), liftSeeds21[27]'(by decide), liftSeeds27[21]'(by decide), liftSeeds33[4]'(by decide)]
theorem checked560 : row560.checked bank560 = true := by decide +kernel

def row561 : ShortRow := ⟨36107765327, [8], true, [5723225260808, 5725439558528, 5854288577282, 8053311832836, 5707697652272, 5707823481440], [], [(256, 0), (257, 1), (272, 2), (273, 2), (288, 3), (289, 4), (320, 5), (321, 5), (336, 2), (337, 2)]⟩
def bank561 : Array TriangleSevenLiftSeed := #[liftSeeds32[21]'(by decide), liftSeeds26[20]'(by decide), liftSeeds33[1]'(by decide), liftSeeds9[22]'(by decide), liftSeeds21[27]'(by decide), liftSeeds27[21]'(by decide)]
theorem checked561 : row561.checked bank561 = true := by decide +kernel

def row562 : ShortRow := ⟨36107862543, [5], true, [5707697652272, 5707823481440, 7633042572064, 5707687084553, 7613522715784, 7906710340618, 8008720524300], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 0), (160, 0), (161, 1), (162, 2), (163, 1), (164, 4), (165, 1), (166, 2)]⟩
def bank562 : Array TriangleSevenLiftSeed := #[liftSeeds20[28]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds4[26]'(by decide), liftSeeds8[2]'(by decide)]
theorem checked562 : row562.checked bank562 = true := by decide +kernel

def row563 : ShortRow := ⟨36107862551, [5], true, [7633042572576, 7906720908336, 7906846737504, 5707687084553, 7613522715784, 7906710340618, 8008720524300], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 3), (160, 4), (161, 1), (162, 2), (163, 1), (164, 4), (165, 1), (166, 2)]⟩
def bank563 : Array TriangleSevenLiftSeed := #[liftSeeds4[2]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds5[2]'(by decide), liftSeeds8[21]'(by decide)]
theorem checked563 : row563.checked bank563 = true := by decide +kernel

def row564 : ShortRow := ⟨36107862559, [5], true, [5707697652272, 5707823481440, 7633042572064, 5707687084553, 7613522715784, 7906710340618, 8008720524300], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 2), (163, 1), (164, 6), (165, 1), (166, 2)]⟩
def bank564 : Array TriangleSevenLiftSeed := #[liftSeeds4[2]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[26]'(by decide), liftSeeds5[2]'(by decide), liftSeeds8[21]'(by decide), liftSeeds8[2]'(by decide)]
theorem checked564 : row564.checked bank564 = true := by decide +kernel

def row565 : ShortRow := ⟨36107862567, [5], true, [7193347826784, 7195361092656, 5707687084553, 7193249400066, 7193249523072, 8008720524300, 7193249399553, 7613522715784, 5723225260808, 7906710340618], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 3), (38, 3), (40, 4), (160, 5), (161, 5), (162, 5), (163, 5), (164, 5), (165, 5), (166, 5), (288, 6), (292, 3)]⟩
def bank565 : Array TriangleSevenLiftSeed := #[liftSeeds4[4]'(by decide), liftSeeds4[12]'(by decide), liftSeeds4[14]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide), liftSeeds9[23]'(by decide)]
theorem checked565 : row565.checked bank565 = true := by decide +kernel

def row566 : ShortRow := ⟨36107862575, [5], true, [5707697652272, 5707823481440, 7633042572064, 5707687084553, 7613522715784, 7906710340618, 8008720524300], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 5), (163, 1), (164, 5), (165, 1), (166, 5)]⟩
def bank566 : Array TriangleSevenLiftSeed := #[liftSeeds20[28]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked566 : row566.checked bank566 = true := by decide +kernel

def row567 : ShortRow := ⟨36107862583, [5], true, [7633042572576, 7906720908336, 7906846737504, 5707687084553, 7613522715784, 7906710340618, 8008720524300], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 2), (163, 1), (164, 5), (165, 1), (166, 2)]⟩
def bank567 : Array TriangleSevenLiftSeed := #[liftSeeds4[2]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked567 : row567.checked bank567 = true := by decide +kernel

def row568 : ShortRow := ⟨36107895311, [5], true, [5707697652272, 5707823481440, 7633042572064, 5707687084553, 5709230826120, 7906710340618, 8008720524300], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 0), (160, 0), (161, 1), (162, 2), (163, 1), (164, 4), (165, 1), (166, 2)]⟩
def bank568 : Array TriangleSevenLiftSeed := #[liftSeeds20[28]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds4[26]'(by decide), liftSeeds8[2]'(by decide)]
theorem checked568 : row568.checked bank568 = true := by decide +kernel

def row569 : ShortRow := ⟨36107895319, [5], true, [4994328748832, 7906720908336, 7906846737504, 5707687084553, 5709230826120, 7906710340618, 8008720524300], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 2), (163, 1), (164, 5), (165, 1), (166, 2)]⟩
def bank569 : Array TriangleSevenLiftSeed := #[liftSeeds4[2]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds31[26]'(by decide), liftSeeds5[2]'(by decide), liftSeeds8[21]'(by decide)]
theorem checked569 : row569.checked bank569 = true := by decide +kernel

def row570 : ShortRow := ⟨36107895327, [5], true, [5707697652272, 5707823481440, 7633042572064, 5707687084553, 5709230826120, 7906710340618, 8008720524300], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 2), (163, 1), (164, 5), (165, 1), (166, 2)]⟩
def bank570 : Array TriangleSevenLiftSeed := #[liftSeeds20[28]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[26]'(by decide), liftSeeds5[2]'(by decide), liftSeeds8[21]'(by decide)]
theorem checked570 : row570.checked bank570 = true := by decide +kernel

def row571 : ShortRow := ⟨36107895335, [5], true, [7193347826784, 7193352004384, 7195361092656, 5707687084553, 5709230826120, 7906710340618, 8008720524300], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 3), (38, 3), (40, 4), (160, 5), (161, 5), (162, 5), (163, 5), (164, 5), (165, 5), (166, 5)]⟩
def bank571 : Array TriangleSevenLiftSeed := #[liftSeeds4[4]'(by decide), liftSeeds4[12]'(by decide), liftSeeds4[14]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked571 : row571.checked bank571 = true := by decide +kernel

def row572 : ShortRow := ⟨36107895343, [5], true, [5707697652272, 5707823481440, 7633042572064, 5707687084553, 5709230826120, 7906710340618, 8008720524300], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 5), (163, 1), (164, 5), (165, 1), (166, 5)]⟩
def bank572 : Array TriangleSevenLiftSeed := #[liftSeeds20[28]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked572 : row572.checked bank572 = true := by decide +kernel

def row573 : ShortRow := ⟨36107895351, [5], true, [4994328748832, 7906720908336, 7906846737504, 5707687084553, 5709230826120, 7906710340618, 8008720524300], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 2), (163, 1), (164, 5), (165, 1), (166, 2)]⟩
def bank573 : Array TriangleSevenLiftSeed := #[liftSeeds33[10]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked573 : row573.checked bank573 = true := by decide +kernel

def row574 : ShortRow := ⟨36107928079, [5], true, [5434019316512, 5707697652272, 5707823481440, 5707687084553, 7906710340618, 7908254082184, 8008720524300], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 2), (163, 1), (164, 6), (165, 1), (166, 2)]⟩
def bank574 : Array TriangleSevenLiftSeed := #[liftSeeds20[28]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds4[26]'(by decide), liftSeeds5[1]'(by decide), liftSeeds8[19]'(by decide), liftSeeds8[2]'(by decide)]
theorem checked574 : row574.checked bank574 = true := by decide +kernel

def row575 : ShortRow := ⟨36107928103, [5], true, [7193347826784, 7193352004896, 7195361092656, 5707687084553, 7906710340618, 7908254082184, 8008720524300], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 3), (38, 3), (40, 4), (160, 5), (161, 5), (162, 5), (163, 5), (164, 5), (165, 5), (166, 5)]⟩
def bank575 : Array TriangleSevenLiftSeed := #[liftSeeds4[4]'(by decide), liftSeeds4[12]'(by decide), liftSeeds4[14]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked575 : row575.checked bank575 = true := by decide +kernel

def row576 : ShortRow := ⟨36107928111, [5], true, [5434019316512, 5707697652272, 5707823481440, 5707687084553, 7906710340618, 7908254082184, 8008720524300], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 5), (163, 1), (164, 5), (165, 1), (166, 5)]⟩
def bank576 : Array TriangleSevenLiftSeed := #[liftSeeds20[28]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked576 : row576.checked bank576 = true := by decide +kernel

def row577 : ShortRow := ⟨36107928119, [5], true, [7633042572576, 7906720908336, 7906846737504, 5707687084553, 7906710340618, 7908254082184, 8008720524300], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 2), (163, 1), (164, 5), (165, 1), (166, 2)]⟩
def bank577 : Array TriangleSevenLiftSeed := #[liftSeeds33[10]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked577 : row577.checked bank577 = true := by decide +kernel

def row578 : ShortRow := ⟨36107993615, [5], true, [5707620237857, 5707697652272, 5707823481440, 5724294808352, 7906643493922, 8025833284644], [], [(32, 0), (40, 1), (160, 0), (168, 2)]⟩
def bank578 : Array TriangleSevenLiftSeed := #[liftSeeds20[29]'(by decide), liftSeeds22[17]'(by decide), liftSeeds32[17]'(by decide)]
theorem checked578 : row578.checked bank578 = true := by decide +kernel

def row579 : ShortRow := ⟨36108026383, [5], true, [5707620237857, 5707697652272, 5707823481440, 5709297672864, 5724294808352, 7906643493922, 8025833284644], [], [(32, 0), (40, 1)]⟩
def bank579 : Array TriangleSevenLiftSeed := #[liftSeeds20[29]'(by decide), liftSeeds22[17]'(by decide)]
theorem checked579 : row579.checked bank579 = true := by decide +kernel

def row580 : ShortRow := ⟨36108255759, [5], true, [5707656364584, 5707697652272, 5707823481440, 5709301973664, 5854288577282, 8053311832836], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (288, 4), (289, 1)]⟩
def bank580 : Array TriangleSevenLiftSeed := #[liftSeeds20[30]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds4[26]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked580 : row580.checked bank580 = true := by decide +kernel

def row581 : ShortRow := ⟨36108255823, [5], true, [5707656364584, 5707697652272, 5707823481440, 5709301973664, 5854288577282, 8053311832836], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (288, 4), (289, 1)]⟩
def bank581 : Array TriangleSevenLiftSeed := #[liftSeeds20[30]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds4[26]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked581 : row581.checked bank581 = true := by decide +kernel

def row582 : ShortRow := ⟨36108288527, [5], true, [5707656364584, 5707697652272, 5707823481440, 5709301973664, 5854288577282, 8053311832836], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (288, 4), (289, 1)]⟩
def bank582 : Array TriangleSevenLiftSeed := #[liftSeeds20[30]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds4[26]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked582 : row582.checked bank582 = true := by decide +kernel

def row583 : ShortRow := ⟨36114022927, [5], true, [5707697652272, 5707823481440, 5707687084553, 5725439558528, 5854288577282, 8008720524300, 7906710340618, 8053311832836, 7760109708552], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 0), (160, 0), (161, 1), (162, 2), (163, 1), (164, 4), (165, 1), (166, 2), (168, 5), (288, 6), (289, 1)]⟩
def bank583 : Array TriangleSevenLiftSeed := #[liftSeeds4[5]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds4[26]'(by decide), liftSeeds8[2]'(by decide), liftSeeds32[17]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked583 : row583.checked bank583 = true := by decide +kernel

def row584 : ShortRow := ⟨36114022935, [4], true, [7906711077912, 7906720908336, 4994226144001, 7908356687040, 8053311833348, 7779507668288, 7924462814592], [519], [(16, 0), (17, 1), (18, 0), (19, 1), (20, 2), (21, 1), (22, 3), (80, 4), (81, 5), (82, 6), (83, 5), (84, 7), (85, 5), (86, 7), (144, 8), (145, 8), (146, 8), (147, 8), (148, 8), (149, 8), (150, 8), (272, 9), (274, 9)]⟩
def bank584 : Array TriangleSevenLiftSeed := #[liftSeeds18[21]'(by decide), liftSeeds2[21]'(by decide), liftSeeds19[20]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[11]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[16]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[7]'(by decide), liftSeeds32[30]'(by decide)]
theorem checked584 : row584.checked bank584 = true := by decide +kernel

def row585 : ShortRow := ⟨36114022943, [5], true, [5707697652272, 5707823481440, 4994226144001, 7906710340618, 5725439558528, 8008720524300, 5707687084553, 5854288577282, 7760109708552, 8053311832836], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 2), (163, 1), (164, 6), (165, 1), (166, 2), (168, 7), (288, 8)]⟩
def bank585 : Array TriangleSevenLiftSeed := #[liftSeeds4[5]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[26]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide), liftSeeds8[2]'(by decide), liftSeeds32[13]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked585 : row585.checked bank585 = true := by decide +kernel

def row586 : ShortRow := ⟨36114022959, [5], true, [5707697652272, 5707823481440, 5707687084553, 5725439558528, 5854288577282, 8008720524300, 7193249399553, 7906710340618, 7760109708552, 8053311832836], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 5), (163, 1), (164, 5), (165, 1), (166, 5), (168, 5), (288, 6)]⟩
def bank586 : Array TriangleSevenLiftSeed := #[liftSeeds4[5]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked586 : row586.checked bank586 = true := by decide +kernel

def row587 : ShortRow := ⟨36114022967, [4], true, [7906711077912, 7906720908336, 4994226144001, 7908356687040, 7193249400066, 8053311833348, 7779507668288, 7924462814592], [519], [(16, 0), (17, 1), (18, 2), (19, 1), (20, 3), (21, 1), (22, 4), (80, 5), (81, 6), (82, 5), (83, 6), (84, 7), (85, 6), (86, 7), (144, 8), (145, 8), (146, 8), (147, 8), (148, 8), (149, 8), (150, 8), (272, 9)]⟩
def bank587 : Array TriangleSevenLiftSeed := #[liftSeeds18[21]'(by decide), liftSeeds2[25]'(by decide), liftSeeds3[9]'(by decide), liftSeeds19[20]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[12]'(by decide), liftSeeds0[3]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[7]'(by decide), liftSeeds32[30]'(by decide)]
theorem checked587 : row587.checked bank587 = true := by decide +kernel

def row588 : ShortRow := ⟨36114023063, [4], true, [7906711077912, 7906720908336, 4994226144001, 7908356687040, 8053311833348, 7779507668288, 7924462814592], [519], [(16, 0), (17, 1), (18, 0), (19, 1), (20, 2), (21, 1), (22, 3), (80, 4), (81, 5), (82, 6), (83, 5), (84, 7), (85, 5), (86, 7), (144, 8), (145, 8), (146, 8), (147, 8), (148, 8), (149, 8), (150, 8), (272, 9), (274, 9)]⟩
def bank588 : Array TriangleSevenLiftSeed := #[liftSeeds18[21]'(by decide), liftSeeds2[21]'(by decide), liftSeeds19[20]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[11]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[16]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[7]'(by decide), liftSeeds32[30]'(by decide)]
theorem checked588 : row588.checked bank588 = true := by decide +kernel

def row589 : ShortRow := ⟨36114023207, [0, 3, 4, 6, 8], false, [5707687084553, 7193249400066, 7193253455040, 7195361092656, 8008720524300, 7193249399553, 7193347826784, 7193249523072, 7235626411032, 7324210111528, 7906710340618, 7760109708552], [519], [(3, 0), (5, 1), (17, 2), (18, 3), (19, 2), (20, 4), (21, 2), (22, 3), (33, 5), (35, 5), (37, 6), (65, 7), (66, 8), (67, 7), (68, 9), (69, 7), (70, 8), (72, 10), (80, 11), (81, 2), (82, 11), (83, 2), (84, 11), (85, 2), (86, 11), (129, 12), (131, 13), (133, 12), (136, 14), (144, 15), (145, 2), (146, 13), (147, 2), (148, 15), (149, 2), (150, 13), (161, 16), (163, 16), (165, 16), (260, 17), (272, 18), (276, 18), (288, 19), (292, 6), (320, 20), (324, 21), (336, 11), (340, 11)]⟩
def bank589 : Array TriangleSevenLiftSeed := #[liftSeeds12[27]'(by decide), liftSeeds15[3]'(by decide), liftSeeds2[25]'(by decide), liftSeeds3[9]'(by decide), liftSeeds19[24]'(by decide), liftSeeds4[12]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[15]'(by decide), liftSeeds23[7]'(by decide), liftSeeds32[4]'(by decide), liftSeeds6[1]'(by decide), liftSeeds6[12]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds32[16]'(by decide), liftSeeds8[12]'(by decide), liftSeeds25[11]'(by decide), liftSeeds27[2]'(by decide), liftSeeds33[2]'(by decide), liftSeeds9[23]'(by decide), liftSeeds27[20]'(by decide), liftSeeds33[5]'(by decide)]
theorem checked589 : row589.checked bank589 = true := by decide +kernel

def row590 : ShortRow := ⟨36114027047, [4], true, [7195361092656, 7235626411032, 7193249399553, 7193253455040, 7193249400066, 7193249523072], [519], [(16, 0), (17, 1), (18, 2), (19, 1), (20, 3), (21, 1), (22, 2), (80, 4), (81, 1), (82, 4), (83, 1), (84, 4), (85, 1), (86, 4), (144, 5), (145, 1), (146, 6), (147, 1), (148, 5), (149, 1), (150, 6), (272, 7), (276, 7), (336, 4), (340, 4)]⟩
def bank590 : Array TriangleSevenLiftSeed := #[liftSeeds18[22]'(by decide), liftSeeds2[25]'(by decide), liftSeeds3[9]'(by decide), liftSeeds19[24]'(by decide), liftSeeds6[12]'(by decide), liftSeeds8[12]'(by decide), liftSeeds7[21]'(by decide), liftSeeds33[2]'(by decide)]
theorem checked590 : row590.checked bank590 = true := by decide +kernel

def row591 : ShortRow := ⟨36114027303, [0], true, [5707687084553, 7193249399553, 7193253455040, 7195361092656, 7193347826784], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 3), (21, 3), (33, 4), (35, 4), (37, 5), (65, 6), (67, 6), (69, 6), (81, 3), (83, 3), (85, 3), (129, 7), (131, 8), (133, 7), (145, 3), (147, 3), (149, 3), (161, 9), (163, 9), (165, 9)]⟩
def bank591 : Array TriangleSevenLiftSeed := #[liftSeeds28[18]'(by decide), liftSeeds12[27]'(by decide), liftSeeds15[3]'(by decide), liftSeeds2[25]'(by decide), liftSeeds4[12]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[15]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked591 : row591.checked bank591 = true := by decide +kernel

def row592 : ShortRow := ⟨36114029095, [4], true, [7195361092656, 7195463697680, 7235626411032, 7193253455040], [519], [(16, 0), (17, 1), (18, 2), (19, 1), (20, 3), (21, 1), (22, 2), (80, 4), (81, 1), (82, 4), (83, 1), (84, 4), (85, 1), (86, 4), (144, 5), (145, 1), (146, 6), (147, 1), (148, 5), (149, 1), (150, 6)]⟩
def bank592 : Array TriangleSevenLiftSeed := #[liftSeeds18[22]'(by decide), liftSeeds2[25]'(by decide), liftSeeds3[9]'(by decide), liftSeeds19[24]'(by decide), liftSeeds6[12]'(by decide), liftSeeds8[12]'(by decide), liftSeeds7[21]'(by decide)]
theorem checked592 : row592.checked bank592 = true := by decide +kernel

def row593 : ShortRow := ⟨36114055695, [5], true, [5707697652272, 5707823481440, 5707687084553, 5725439558528, 5854288577282, 8008720524300, 5709230826120, 8053311832836, 7779405062920, 7906710340618], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 0), (160, 0), (161, 1), (162, 2), (163, 1), (164, 4), (165, 1), (166, 2), (288, 5), (289, 1)]⟩
def bank593 : Array TriangleSevenLiftSeed := #[liftSeeds4[5]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds4[26]'(by decide), liftSeeds8[2]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked593 : row593.checked bank593 = true := by decide +kernel

def row594 : ShortRow := ⟨36114055703, [5], true, [4994328748832, 7906720908336, 7906846737504, 5707687084553, 5709230826120, 7906710340618, 8008720524300], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 3), (160, 4), (161, 1), (162, 2), (163, 1), (164, 4), (165, 1), (166, 2)]⟩
def bank594 : Array TriangleSevenLiftSeed := #[liftSeeds33[11]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide)]
theorem checked594 : row594.checked bank594 = true := by decide +kernel

def row595 : ShortRow := ⟨36114055711, [5], true, [4994328748832, 5707697652272, 5707823481440, 5707687084553, 5709230826120, 7906710340618, 8008720524300], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 2), (163, 1), (164, 6), (165, 1), (166, 2)]⟩
def bank595 : Array TriangleSevenLiftSeed := #[liftSeeds4[5]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[26]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide), liftSeeds8[2]'(by decide)]
theorem checked595 : row595.checked bank595 = true := by decide +kernel

def row596 : ShortRow := ⟨36114055719, [5], true, [7193347826784, 7193352004384, 7195361092656, 5707687084553, 5709230826120, 7906710340618, 8008720524300], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 3), (38, 3), (40, 4), (160, 5), (161, 5), (162, 5), (163, 5), (164, 5), (165, 5), (166, 5)]⟩
def bank596 : Array TriangleSevenLiftSeed := #[liftSeeds20[31]'(by decide), liftSeeds4[12]'(by decide), liftSeeds4[14]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked596 : row596.checked bank596 = true := by decide +kernel

def row597 : ShortRow := ⟨36114055727, [5], true, [5707697652272, 5707823481440, 7193352004384, 5707687084553, 5709230826120, 7906710340618, 8008720524300], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 5), (163, 1), (164, 5), (165, 1), (166, 5)]⟩
def bank597 : Array TriangleSevenLiftSeed := #[liftSeeds4[5]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked597 : row597.checked bank597 = true := by decide +kernel

def row598 : ShortRow := ⟨36114055735, [5], true, [4994328748832, 7906720908336, 7906846737504, 5707687084553, 5709230826120, 7906710340618, 8008720524300], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 2), (163, 1), (164, 5), (165, 1), (166, 2)]⟩
def bank598 : Array TriangleSevenLiftSeed := #[liftSeeds33[11]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked598 : row598.checked bank598 = true := by decide +kernel

def row599 : ShortRow := ⟨36114088463, [5], true, [5434019316512, 5707697652272, 5707823481440, 5707687084553, 7906710340618, 7908254082184, 8008720524300], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 0), (160, 0), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank599 : Array TriangleSevenLiftSeed := #[liftSeeds33[12]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds8[2]'(by decide)]
theorem checked599 : row599.checked bank599 = true := by decide +kernel

def row600 : ShortRow := ⟨36114088471, [5], true, [7906720908336, 7906846737504, 4994226144001, 7906710340618, 7908254082184, 8053311833348, 5707687084553, 7924462814592, 7779405063432, 8008720524300], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2), (288, 6), (290, 2)]⟩
def bank600 : Array TriangleSevenLiftSeed := #[liftSeeds21[0]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked600 : row600.checked bank600 = true := by decide +kernel

def row601 : ShortRow := ⟨36114088479, [5], true, [5434019316512, 5707697652272, 5707823481440, 5707687084553, 7906710340618, 7908254082184, 8008720524300], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank601 : Array TriangleSevenLiftSeed := #[liftSeeds33[12]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide)]
theorem checked601 : row601.checked bank601 = true := by decide +kernel

def row602 : ShortRow := ⟨36114088487, [5], true, [7193347826784, 7193352004896, 7195361092656, 5707687084553, 7906710340618, 7908254082184, 8008720524300], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 3), (38, 3), (40, 4), (160, 5), (161, 5), (162, 5), (163, 5), (164, 5), (165, 5), (166, 5)]⟩
def bank602 : Array TriangleSevenLiftSeed := #[liftSeeds21[1]'(by decide), liftSeeds4[12]'(by decide), liftSeeds4[14]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked602 : row602.checked bank602 = true := by decide +kernel

def row603 : ShortRow := ⟨36114088495, [5], true, [5434019316512, 5707697652272, 5707823481440, 5707687084553, 7906710340618, 7908254082184, 8008720524300], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 5), (163, 1), (164, 5), (165, 1), (166, 5)]⟩
def bank603 : Array TriangleSevenLiftSeed := #[liftSeeds33[12]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked603 : row603.checked bank603 = true := by decide +kernel

def row604 : ShortRow := ⟨36114088503, [5], true, [7193352004896, 7906720908336, 7906846737504, 5707687084553, 7906710340618, 7908254082184, 8008720524300], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 2), (163, 1), (164, 5), (165, 1), (166, 2)]⟩
def bank604 : Array TriangleSevenLiftSeed := #[liftSeeds20[15]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked604 : row604.checked bank604 = true := by decide +kernel

def row605 : ShortRow := ⟨36114121231, [5], true, [5434019316512, 5707697652272, 5707823481440, 5707687084553, 5709230826120, 7906710340618, 8008720524300], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 0), (160, 0), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank605 : Array TriangleSevenLiftSeed := #[liftSeeds33[12]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds8[2]'(by decide)]
theorem checked605 : row605.checked bank605 = true := by decide +kernel

def row606 : ShortRow := ⟨36114121239, [5], true, [4994328748832, 7906720908336, 7906846737504, 5707687084553, 5709230826120, 7906710340618, 8008720524300], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank606 : Array TriangleSevenLiftSeed := #[liftSeeds33[11]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide)]
theorem checked606 : row606.checked bank606 = true := by decide +kernel

def row607 : ShortRow := ⟨36114121247, [5], true, [5434019316512, 5707697652272, 5707823481440, 5707687084553, 5709230826120, 7906710340618, 8008720524300], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank607 : Array TriangleSevenLiftSeed := #[liftSeeds33[12]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide)]
theorem checked607 : row607.checked bank607 = true := by decide +kernel

def row608 : ShortRow := ⟨36114121255, [5], true, [7193347826784, 7193352004384, 7195361092656, 5707687084553, 5709230826120, 7906710340618, 8008720524300], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 3), (38, 3), (40, 4), (160, 5), (161, 5), (162, 5), (163, 5), (164, 5), (165, 5), (166, 5)]⟩
def bank608 : Array TriangleSevenLiftSeed := #[liftSeeds20[31]'(by decide), liftSeeds4[12]'(by decide), liftSeeds4[14]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked608 : row608.checked bank608 = true := by decide +kernel

def row609 : ShortRow := ⟨36114121263, [5], true, [5434019316512, 5707697652272, 5707823481440, 5707687084553, 5709230826120, 7906710340618, 8008720524300], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 5), (163, 1), (164, 5), (165, 1), (166, 5)]⟩
def bank609 : Array TriangleSevenLiftSeed := #[liftSeeds33[12]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked609 : row609.checked bank609 = true := by decide +kernel

def row610 : ShortRow := ⟨36114121271, [5], true, [4994328748832, 7906720908336, 7906846737504, 5707687084553, 5709230826120, 7906710340618, 8008720524300], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 2), (163, 1), (164, 5), (165, 1), (166, 2)]⟩
def bank610 : Array TriangleSevenLiftSeed := #[liftSeeds33[11]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked610 : row610.checked bank610 = true := by decide +kernel

def row611 : ShortRow := ⟨36114153999, [5], true, [5707697652272, 5707823481440, 7633042572064, 5707687084553, 7613522715784, 7906710340618, 8008720524300], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 0), (160, 0), (161, 1), (162, 2), (163, 1), (164, 4), (165, 1), (166, 2)]⟩
def bank611 : Array TriangleSevenLiftSeed := #[liftSeeds4[5]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds4[26]'(by decide), liftSeeds8[2]'(by decide)]
theorem checked611 : row611.checked bank611 = true := by decide +kernel

def row612 : ShortRow := ⟨36114154007, [5], true, [7633042572576, 7906720908336, 7906846737504, 5707687084553, 7613522715784, 7906710340618, 8008720524300], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 3), (160, 4), (161, 1), (162, 2), (163, 1), (164, 4), (165, 1), (166, 2)]⟩
def bank612 : Array TriangleSevenLiftSeed := #[liftSeeds21[2]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide)]
theorem checked612 : row612.checked bank612 = true := by decide +kernel

def row613 : ShortRow := ⟨36114154015, [5], true, [5707697652272, 5707823481440, 7633042572064, 5707687084553, 7613522715784, 7906710340618, 8008720524300], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 2), (163, 1), (164, 6), (165, 1), (166, 2)]⟩
def bank613 : Array TriangleSevenLiftSeed := #[liftSeeds4[5]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[26]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide), liftSeeds8[2]'(by decide)]
theorem checked613 : row613.checked bank613 = true := by decide +kernel

def row614 : ShortRow := ⟨36114154023, [0, 3, 4, 5, 8], false, [5707687084553, 7193249400066, 7193347826784, 7193249523072, 7195361092656, 8008720524300, 7193253455040, 7193249399553, 7235626411032, 7906710340618, 7760109708552, 7613522715784], [519], [(3, 0), (5, 1), (17, 2), (18, 3), (19, 2), (20, 4), (21, 2), (22, 3), (33, 5), (34, 6), (35, 5), (36, 7), (37, 7), (38, 7), (40, 8), (65, 9), (67, 9), (69, 9), (72, 10), (80, 11), (81, 2), (82, 11), (83, 2), (84, 11), (85, 2), (86, 11), (129, 12), (131, 13), (133, 12), (144, 14), (145, 2), (146, 13), (147, 2), (148, 14), (149, 2), (150, 13), (160, 15), (161, 15), (162, 15), (163, 15), (164, 15), (165, 15), (166, 15), (260, 16), (272, 17), (276, 17), (288, 18), (292, 7), (320, 19), (324, 20), (336, 11), (340, 11)]⟩
def bank614 : Array TriangleSevenLiftSeed := #[liftSeeds29[5]'(by decide), liftSeeds29[20]'(by decide), liftSeeds2[25]'(by decide), liftSeeds3[9]'(by decide), liftSeeds19[24]'(by decide), liftSeeds4[12]'(by decide), liftSeeds4[14]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds5[15]'(by decide), liftSeeds6[1]'(by decide), liftSeeds6[12]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds8[12]'(by decide), liftSeeds25[11]'(by decide), liftSeeds27[6]'(by decide), liftSeeds33[2]'(by decide), liftSeeds9[23]'(by decide), liftSeeds27[31]'(by decide), liftSeeds33[5]'(by decide)]
theorem checked614 : row614.checked bank614 = true := by decide +kernel

def row615 : ShortRow := ⟨36114154031, [5], true, [5707697652272, 5707823481440, 7633042572064, 5707687084553, 7613522715784, 7906710340618, 8008720524300], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 5), (163, 1), (164, 5), (165, 1), (166, 5)]⟩
def bank615 : Array TriangleSevenLiftSeed := #[liftSeeds4[5]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked615 : row615.checked bank615 = true := by decide +kernel

def row616 : ShortRow := ⟨36114154039, [5], true, [7633042572576, 7906720908336, 7906846737504, 5707687084553, 7613522715784, 7906710340618, 8008720524300], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 2), (163, 1), (164, 5), (165, 1), (166, 2)]⟩
def bank616 : Array TriangleSevenLiftSeed := #[liftSeeds21[2]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked616 : row616.checked bank616 = true := by decide +kernel

def row617 : ShortRow := ⟨36114154279, [0], true, [5707687084553, 7193249399553, 7193253455040, 7195361092656, 7193347826784], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 3), (21, 3), (33, 4), (35, 4), (37, 5), (65, 6), (67, 6), (69, 6), (81, 3), (83, 3), (85, 3), (129, 7), (131, 8), (133, 7), (145, 3), (147, 3), (149, 3), (161, 9), (163, 9), (165, 9)]⟩
def bank617 : Array TriangleSevenLiftSeed := #[liftSeeds10[18]'(by decide), liftSeeds12[27]'(by decide), liftSeeds15[3]'(by decide), liftSeeds2[25]'(by decide), liftSeeds4[12]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[15]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked617 : row617.checked bank617 = true := by decide +kernel

def row618 : ShortRow := ⟨36114158119, [5], true, [7193347826784, 7195361092656, 5707687084553, 7193249400066, 7193249523072, 8008720524300, 7193249399553, 7613522715784, 7760109708552, 7906710340618], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 3), (38, 3), (40, 4), (160, 5), (161, 5), (162, 5), (163, 5), (164, 5), (165, 5), (166, 5), (288, 6), (292, 3)]⟩
def bank618 : Array TriangleSevenLiftSeed := #[liftSeeds31[18]'(by decide), liftSeeds4[12]'(by decide), liftSeeds4[14]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide), liftSeeds9[23]'(by decide)]
theorem checked618 : row618.checked bank618 = true := by decide +kernel

def row619 : ShortRow := ⟨36114158375, [5], true, [7193347826784, 7195361092656, 7324210111528, 7193249399553, 7193249400066, 7193249523072], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 3), (38, 3), (160, 4), (161, 4), (162, 4), (163, 4), (164, 4), (165, 4), (166, 4), (288, 5), (292, 3)]⟩
def bank619 : Array TriangleSevenLiftSeed := #[liftSeeds31[17]'(by decide), liftSeeds4[12]'(by decide), liftSeeds4[14]'(by decide), liftSeeds21[29]'(by decide), liftSeeds25[11]'(by decide), liftSeeds9[23]'(by decide)]
theorem checked619 : row619.checked bank619 = true := by decide +kernel

def row620 : ShortRow := ⟨36114186767, [5], true, [5707697652272, 5707823481440, 7633042572064, 5707687084553, 5709230826120, 7906710340618, 8008720524300], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 2), (163, 1), (164, 6), (165, 1), (166, 2)]⟩
def bank620 : Array TriangleSevenLiftSeed := #[liftSeeds4[5]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds4[26]'(by decide), liftSeeds22[15]'(by decide), liftSeeds25[15]'(by decide), liftSeeds8[2]'(by decide)]
theorem checked620 : row620.checked bank620 = true := by decide +kernel

def row621 : ShortRow := ⟨36114186775, [5], true, [4994328748832, 7906720908336, 7906846737504, 5707687084553, 5709230826120, 7906710340618, 8008720524300], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 3), (160, 4), (161, 1), (162, 2), (163, 1), (164, 4), (165, 1), (166, 2)]⟩
def bank621 : Array TriangleSevenLiftSeed := #[liftSeeds33[11]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide)]
theorem checked621 : row621.checked bank621 = true := by decide +kernel

def row622 : ShortRow := ⟨36114186783, [5], true, [5707697652272, 5707823481440, 7633042572064, 5707687084553, 5709230826120, 7906710340618, 8008720524300], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 2), (163, 1), (164, 5), (165, 1), (166, 2)]⟩
def bank622 : Array TriangleSevenLiftSeed := #[liftSeeds33[11]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[26]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide)]
theorem checked622 : row622.checked bank622 = true := by decide +kernel

def row623 : ShortRow := ⟨36114186791, [5], true, [7193347826784, 7193352004384, 7195361092656, 5707687084553, 5709230826120, 7906710340618, 8008720524300], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 3), (38, 3), (40, 4), (160, 5), (161, 5), (162, 5), (163, 5), (164, 5), (165, 5), (166, 5)]⟩
def bank623 : Array TriangleSevenLiftSeed := #[liftSeeds20[31]'(by decide), liftSeeds4[12]'(by decide), liftSeeds4[14]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked623 : row623.checked bank623 = true := by decide +kernel

def row624 : ShortRow := ⟨36114186799, [5], true, [5707697652272, 5707823481440, 7633042572064, 5707687084553, 5709230826120, 7906710340618, 8008720524300], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 5), (163, 1), (164, 5), (165, 1), (166, 5)]⟩
def bank624 : Array TriangleSevenLiftSeed := #[liftSeeds20[31]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked624 : row624.checked bank624 = true := by decide +kernel

def row625 : ShortRow := ⟨36114186807, [5], true, [4994328748832, 7906720908336, 7906846737504, 5707687084553, 5709230826120, 7906710340618, 8008720524300], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 2), (163, 1), (164, 5), (165, 1), (166, 2)]⟩
def bank625 : Array TriangleSevenLiftSeed := #[liftSeeds33[11]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked625 : row625.checked bank625 = true := by decide +kernel

def row626 : ShortRow := ⟨36114219535, [5], true, [5434019316512, 5707697652272, 5707823481440, 5707687084553, 7906710340618, 7908254082184, 8008720524300], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 0), (160, 0), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank626 : Array TriangleSevenLiftSeed := #[liftSeeds33[12]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds8[2]'(by decide)]
theorem checked626 : row626.checked bank626 = true := by decide +kernel

def row627 : ShortRow := ⟨36114219543, [5], true, [7633042572576, 7906720908336, 7906846737504, 5707687084553, 7906710340618, 7908254082184, 8008720524300], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank627 : Array TriangleSevenLiftSeed := #[liftSeeds21[2]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide)]
theorem checked627 : row627.checked bank627 = true := by decide +kernel

def row628 : ShortRow := ⟨36114219551, [5], true, [5434019316512, 5707697652272, 5707823481440, 5707687084553, 7906710340618, 7908254082184, 8008720524300], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank628 : Array TriangleSevenLiftSeed := #[liftSeeds33[12]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide)]
theorem checked628 : row628.checked bank628 = true := by decide +kernel

def row629 : ShortRow := ⟨36114219559, [5], true, [7193347826784, 7193352004896, 7195361092656, 5707687084553, 7906710340618, 7908254082184, 8008720524300], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 3), (38, 3), (40, 4), (160, 5), (161, 5), (162, 5), (163, 5), (164, 5), (165, 5), (166, 5)]⟩
def bank629 : Array TriangleSevenLiftSeed := #[liftSeeds21[1]'(by decide), liftSeeds4[12]'(by decide), liftSeeds4[14]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked629 : row629.checked bank629 = true := by decide +kernel

def row630 : ShortRow := ⟨36114219567, [5], true, [5434019316512, 5707697652272, 5707823481440, 5707687084553, 7906710340618, 7908254082184, 8008720524300], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 5), (163, 1), (164, 5), (165, 1), (166, 5)]⟩
def bank630 : Array TriangleSevenLiftSeed := #[liftSeeds33[12]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked630 : row630.checked bank630 = true := by decide +kernel

def row631 : ShortRow := ⟨36114219575, [5], true, [7633042572576, 7906720908336, 7906846737504, 5707687084553, 7906710340618, 7908254082184, 8008720524300], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 2), (163, 1), (164, 5), (165, 1), (166, 2)]⟩
def bank631 : Array TriangleSevenLiftSeed := #[liftSeeds20[15]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked631 : row631.checked bank631 = true := by decide +kernel

def row632 : ShortRow := ⟨36114547223, [8], true, [4994226144001, 7760109708552, 7779476210976, 7779507668288, 7924462814592, 8053311833348], [], [(256, 0), (258, 1), (272, 2), (274, 2)]⟩
def bank632 : Array TriangleSevenLiftSeed := #[liftSeeds26[6]'(by decide), liftSeeds9[11]'(by decide), liftSeeds32[30]'(by decide)]
theorem checked632 : row632.checked bank632 = true := by decide +kernel

def row633 : ShortRow := ⟨36114547239, [5], true, [7193347826784, 7193756771488, 7195361092656, 7236129727528, 7193249399553, 7193249400066], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 3), (38, 3), (288, 4), (292, 3)]⟩
def bank633 : Array TriangleSevenLiftSeed := #[liftSeeds21[3]'(by decide), liftSeeds4[12]'(by decide), liftSeeds4[14]'(by decide), liftSeeds21[29]'(by decide), liftSeeds9[23]'(by decide)]
theorem checked633 : row633.checked bank633 = true := by decide +kernel

def row634 : ShortRow := ⟨36114547495, [5], true, [7193347826784, 7193756771488, 7195361092656, 7236129727528, 7193249399553, 7193249400066], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 3), (38, 3), (288, 4), (292, 3)]⟩
def bank634 : Array TriangleSevenLiftSeed := #[liftSeeds21[3]'(by decide), liftSeeds4[12]'(by decide), liftSeeds4[14]'(by decide), liftSeeds21[29]'(by decide), liftSeeds9[23]'(by decide)]
theorem checked634 : row634.checked bank634 = true := by decide +kernel

def row635 : ShortRow := ⟨36114678311, [5], true, [7193347826784, 7193756771488, 7195361092656, 7236129727528, 7193249399553, 7193249400066], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 3), (38, 3), (288, 4), (292, 3)]⟩
def bank635 : Array TriangleSevenLiftSeed := #[liftSeeds21[3]'(by decide), liftSeeds4[12]'(by decide), liftSeeds4[14]'(by decide), liftSeeds21[29]'(by decide), liftSeeds9[23]'(by decide)]
theorem checked635 : row635.checked bank635 = true := by decide +kernel

def row636 : ShortRow := ⟨36116120079, [5], true, [5707697652272, 5707823481440, 5707687084553, 5725439558528, 5854288577282, 8008720524300, 7906710340618, 8053311832836, 5723225260808], [519, 645], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 0), (160, 0), (161, 1), (162, 2), (163, 1), (164, 4), (166, 2), (168, 5), (288, 6), (289, 1)]⟩
def bank636 : Array TriangleSevenLiftSeed := #[liftSeeds4[5]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds4[26]'(by decide), liftSeeds8[2]'(by decide), liftSeeds32[17]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked636 : row636.checked bank636 = true := by decide +kernel

def row637 : ShortRow := ⟨36116120087, [5], true, [7906720908336, 7906846737504, 4994226144001, 7906710340618, 7924462814592, 8008720524300, 5707687084553, 8053311833348, 5723225260808], [519, 645], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 3), (160, 4), (161, 1), (162, 2), (163, 1), (164, 4), (166, 2), (168, 5), (288, 6), (290, 2)]⟩
def bank637 : Array TriangleSevenLiftSeed := #[liftSeeds4[2]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked637 : row637.checked bank637 = true := by decide +kernel

def row638 : ShortRow := ⟨36116120095, [5], true, [5707697652272, 5707823481440, 4994226144001, 7906710340618, 5725439558528, 8008720524300, 5707687084553, 5854288577282, 5723225260808, 8053311832836], [519, 645], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 2), (163, 1), (164, 6), (166, 2), (168, 7), (288, 8)]⟩
def bank638 : Array TriangleSevenLiftSeed := #[liftSeeds4[2]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[26]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide), liftSeeds8[2]'(by decide), liftSeeds32[13]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked638 : row638.checked bank638 = true := by decide +kernel

def row639 : ShortRow := ⟨36116120103, [5], true, [7193347826784, 7195361092656, 5707687084553, 7193249400066, 7193249523072, 8008720524300, 7193249399553, 7906710340618, 5723225260808], [519, 645], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 3), (38, 3), (40, 4), (160, 5), (161, 5), (162, 5), (163, 5), (164, 5), (166, 5), (168, 5), (288, 6), (292, 3)]⟩
def bank639 : Array TriangleSevenLiftSeed := #[liftSeeds4[4]'(by decide), liftSeeds4[12]'(by decide), liftSeeds4[14]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide), liftSeeds9[23]'(by decide)]
theorem checked639 : row639.checked bank639 = true := by decide +kernel

def row640 : ShortRow := ⟨36116120111, [5], true, [5707697652272, 5707823481440, 5707687084553, 5725439558528, 5854288577282, 8008720524300, 7193249399553, 7906710340618, 5723225260808, 8053311832836], [519, 645], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 5), (163, 1), (164, 5), (166, 5), (168, 5), (288, 6)]⟩
def bank640 : Array TriangleSevenLiftSeed := #[liftSeeds4[5]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked640 : row640.checked bank640 = true := by decide +kernel

def row641 : ShortRow := ⟨36116120119, [5], true, [7906720908336, 7906846737504, 4994226144001, 7906710340618, 7924462814592, 8008720524300, 5707687084553, 7193249400066, 5723225260808, 8053311833348], [519, 645], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 2), (163, 1), (164, 5), (166, 2), (168, 5), (288, 6)]⟩
def bank641 : Array TriangleSevenLiftSeed := #[liftSeeds4[2]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked641 : row641.checked bank641 = true := by decide +kernel

def row642 : ShortRow := ⟨36116152847, [5], true, [5707697652272, 5707823481440, 5707687084553, 5725439558528, 5854288577282, 8008720524300, 5709230826120, 8053311832836, 7779405062920, 7906710340618], [519, 645], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 2), (163, 1), (164, 6), (166, 2), (288, 7), (289, 1)]⟩
def bank642 : Array TriangleSevenLiftSeed := #[liftSeeds4[5]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds4[26]'(by decide), liftSeeds22[17]'(by decide), liftSeeds25[15]'(by decide), liftSeeds8[2]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked642 : row642.checked bank642 = true := by decide +kernel

def row643 : ShortRow := ⟨36116152855, [5], true, [4994328748832, 7906720908336, 7906846737504, 5707687084553, 5709230826120, 7906710340618, 8008720524300], [519, 645], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 2), (163, 1), (164, 5), (166, 2)]⟩
def bank643 : Array TriangleSevenLiftSeed := #[liftSeeds4[2]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds33[11]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide)]
theorem checked643 : row643.checked bank643 = true := by decide +kernel

def row644 : ShortRow := ⟨36116152863, [5], true, [4994328748832, 5707697652272, 5707823481440, 5707687084553, 5709230826120, 7906710340618, 8008720524300], [519, 645], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 2), (163, 1), (164, 5), (166, 2)]⟩
def bank644 : Array TriangleSevenLiftSeed := #[liftSeeds33[11]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[26]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide)]
theorem checked644 : row644.checked bank644 = true := by decide +kernel

def row645 : ShortRow := ⟨36116152871, [5], true, [7193347826784, 7193352004384, 7195361092656, 5707687084553, 5709230826120, 7906710340618, 8008720524300], [519, 645], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 3), (38, 3), (40, 4), (160, 5), (161, 5), (162, 5), (163, 5), (164, 5), (166, 5)]⟩
def bank645 : Array TriangleSevenLiftSeed := #[liftSeeds4[4]'(by decide), liftSeeds4[12]'(by decide), liftSeeds4[14]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked645 : row645.checked bank645 = true := by decide +kernel

def row646 : ShortRow := ⟨36116152879, [5], true, [5707697652272, 5707823481440, 7193352004384, 5707687084553, 5709230826120, 7906710340618, 8008720524300], [519, 645], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 5), (163, 1), (164, 5), (166, 5)]⟩
def bank646 : Array TriangleSevenLiftSeed := #[liftSeeds20[31]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked646 : row646.checked bank646 = true := by decide +kernel

def row647 : ShortRow := ⟨36116152887, [5], true, [4994328748832, 7906720908336, 7906846737504, 5707687084553, 5709230826120, 7906710340618, 8008720524300], [519, 645], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 2), (163, 1), (164, 5), (166, 2)]⟩
def bank647 : Array TriangleSevenLiftSeed := #[liftSeeds33[11]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked647 : row647.checked bank647 = true := by decide +kernel

def row648 : ShortRow := ⟨36116185615, [5], true, [5434019316512, 5707697652272, 5707823481440, 5707687084553, 7906710340618, 7908254082184, 8008720524300], [519, 645], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 0), (160, 0), (161, 1), (162, 2), (163, 1), (164, 3), (166, 2)]⟩
def bank648 : Array TriangleSevenLiftSeed := #[liftSeeds33[12]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds8[2]'(by decide)]
theorem checked648 : row648.checked bank648 = true := by decide +kernel

def row649 : ShortRow := ⟨36116185623, [5], true, [7906720908336, 7906846737504, 4994226144001, 7906710340618, 7908254082184, 8053311833348, 5707687084553, 7924462814592, 5723225260808, 8008720524300], [519, 645], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (166, 2), (288, 6), (290, 2)]⟩
def bank649 : Array TriangleSevenLiftSeed := #[liftSeeds4[2]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked649 : row649.checked bank649 = true := by decide +kernel

def row650 : ShortRow := ⟨36116185631, [5], true, [5434019316512, 5707697652272, 5707823481440, 5707687084553, 7906710340618, 7908254082184, 8008720524300], [519, 645], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (166, 2)]⟩
def bank650 : Array TriangleSevenLiftSeed := #[liftSeeds33[12]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide)]
theorem checked650 : row650.checked bank650 = true := by decide +kernel

def row651 : ShortRow := ⟨36116185639, [5], true, [7193347826784, 7193352004896, 7195361092656, 5707687084553, 7906710340618, 7908254082184, 8008720524300], [519, 645], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 3), (38, 3), (40, 4), (160, 5), (161, 5), (162, 5), (163, 5), (164, 5), (166, 5)]⟩
def bank651 : Array TriangleSevenLiftSeed := #[liftSeeds4[4]'(by decide), liftSeeds4[12]'(by decide), liftSeeds4[14]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked651 : row651.checked bank651 = true := by decide +kernel

def row652 : ShortRow := ⟨36116185647, [5], true, [5434019316512, 5707697652272, 5707823481440, 5707687084553, 7906710340618, 7908254082184, 8008720524300], [519, 645], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 5), (163, 1), (164, 5), (166, 5)]⟩
def bank652 : Array TriangleSevenLiftSeed := #[liftSeeds33[12]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked652 : row652.checked bank652 = true := by decide +kernel

def row653 : ShortRow := ⟨36116185655, [5], true, [7193352004896, 7906720908336, 7906846737504, 5707687084553, 7906710340618, 7908254082184, 8008720524300], [519, 645], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 2), (163, 1), (164, 5), (166, 2)]⟩
def bank653 : Array TriangleSevenLiftSeed := #[liftSeeds20[15]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked653 : row653.checked bank653 = true := by decide +kernel

def row654 : ShortRow := ⟨36116218383, [5], true, [5434019316512, 5707697652272, 5707823481440, 5707687084553, 5709230826120, 7906710340618, 8008720524300], [519, 645], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 0), (160, 0), (161, 1), (162, 2), (163, 1), (164, 3), (166, 2)]⟩
def bank654 : Array TriangleSevenLiftSeed := #[liftSeeds33[12]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds4[26]'(by decide)]
theorem checked654 : row654.checked bank654 = true := by decide +kernel

def row655 : ShortRow := ⟨36116218391, [5], true, [4994328748832, 7906720908336, 7906846737504, 5707687084553, 5709230826120, 7906710340618, 8008720524300], [519, 645], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (166, 2)]⟩
def bank655 : Array TriangleSevenLiftSeed := #[liftSeeds33[11]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide)]
theorem checked655 : row655.checked bank655 = true := by decide +kernel

def row656 : ShortRow := ⟨36116218399, [5], true, [5434019316512, 5707697652272, 5707823481440, 5707687084553, 5709230826120, 7906710340618, 8008720524300], [519, 645], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (166, 2)]⟩
def bank656 : Array TriangleSevenLiftSeed := #[liftSeeds33[12]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide)]
theorem checked656 : row656.checked bank656 = true := by decide +kernel

def row657 : ShortRow := ⟨36116218407, [5], true, [7193347826784, 7193352004384, 7195361092656, 5707687084553, 5709230826120, 7906710340618, 8008720524300], [519, 645], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 3), (38, 3), (40, 4), (160, 5), (161, 5), (162, 5), (163, 5), (164, 5), (166, 5)]⟩
def bank657 : Array TriangleSevenLiftSeed := #[liftSeeds20[31]'(by decide), liftSeeds4[12]'(by decide), liftSeeds4[14]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked657 : row657.checked bank657 = true := by decide +kernel

def row658 : ShortRow := ⟨36116218415, [5], true, [5434019316512, 5707697652272, 5707823481440, 5707687084553, 5709230826120, 7906710340618, 8008720524300], [519, 645], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 5), (163, 1), (164, 5), (166, 2)]⟩
def bank658 : Array TriangleSevenLiftSeed := #[liftSeeds33[12]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked658 : row658.checked bank658 = true := by decide +kernel

def row659 : ShortRow := ⟨36116218423, [5], true, [4994328748832, 7906720908336, 7906846737504, 5707687084553, 5709230826120, 7906710340618, 8008720524300], [519, 645], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 2), (163, 1), (164, 5), (166, 2)]⟩
def bank659 : Array TriangleSevenLiftSeed := #[liftSeeds33[11]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked659 : row659.checked bank659 = true := by decide +kernel

def row660 : ShortRow := ⟨36116251151, [5], true, [5707697652272, 5707823481440, 7633042572064, 5707687084553, 7613522715784, 7906710340618, 8008720524300], [519, 645], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 4), (161, 1), (162, 2), (163, 1), (164, 5), (166, 2)]⟩
def bank660 : Array TriangleSevenLiftSeed := #[liftSeeds4[5]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds4[26]'(by decide), liftSeeds20[28]'(by decide), liftSeeds8[2]'(by decide)]
theorem checked660 : row660.checked bank660 = true := by decide +kernel

def row661 : ShortRow := ⟨36116251159, [5], true, [7633042572576, 7906720908336, 7906846737504, 5707687084553, 7613522715784, 7906710340618, 8008720524300], [519, 645], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 2), (163, 1), (164, 5), (166, 2)]⟩
def bank661 : Array TriangleSevenLiftSeed := #[liftSeeds4[2]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds21[2]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide)]
theorem checked661 : row661.checked bank661 = true := by decide +kernel

def row662 : ShortRow := ⟨36116251167, [5], true, [5707697652272, 5707823481440, 7633042572064, 5707687084553, 7613522715784, 7906710340618, 8008720524300], [519, 645], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 2), (163, 1), (164, 5), (166, 2)]⟩
def bank662 : Array TriangleSevenLiftSeed := #[liftSeeds20[28]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[26]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide)]
theorem checked662 : row662.checked bank662 = true := by decide +kernel

def row663 : ShortRow := ⟨36116251175, [5], true, [7193347826784, 7195361092656, 5707687084553, 7193249400066, 7193249523072, 8008720524300, 7193249399553, 7613522715784, 5723225260808, 7906710340618], [519, 645], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 3), (38, 3), (40, 4), (160, 5), (161, 5), (162, 5), (163, 5), (164, 5), (166, 5), (288, 6), (292, 3)]⟩
def bank663 : Array TriangleSevenLiftSeed := #[liftSeeds4[4]'(by decide), liftSeeds4[12]'(by decide), liftSeeds4[14]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide), liftSeeds9[23]'(by decide)]
theorem checked663 : row663.checked bank663 = true := by decide +kernel

def row664 : ShortRow := ⟨36116251183, [5], true, [5707697652272, 5707823481440, 7633042572064, 5707687084553, 7613522715784, 7906710340618, 8008720524300], [519, 645], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 5), (163, 1), (164, 5), (166, 5)]⟩
def bank664 : Array TriangleSevenLiftSeed := #[liftSeeds20[28]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked664 : row664.checked bank664 = true := by decide +kernel

def row665 : ShortRow := ⟨36116251191, [5], true, [7633042572576, 7906720908336, 7906846737504, 5707687084553, 7613522715784, 7906710340618, 8008720524300], [519, 645], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 2), (163, 1), (164, 5), (166, 2)]⟩
def bank665 : Array TriangleSevenLiftSeed := #[liftSeeds21[2]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked665 : row665.checked bank665 = true := by decide +kernel

def row666 : ShortRow := ⟨36116316687, [5], true, [5434019316512, 5707697652272, 5707823481440, 5707687084553, 7906710340618, 7908254082184, 8008720524300], [519, 645], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 0), (160, 0), (161, 1), (162, 2), (163, 1), (164, 3), (166, 2)]⟩
def bank666 : Array TriangleSevenLiftSeed := #[liftSeeds33[12]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds4[26]'(by decide)]
theorem checked666 : row666.checked bank666 = true := by decide +kernel

def row667 : ShortRow := ⟨36116316695, [5], true, [7633042572576, 7906720908336, 7906846737504, 5707687084553, 7906710340618, 7908254082184, 8008720524300], [519, 645], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (166, 2)]⟩
def bank667 : Array TriangleSevenLiftSeed := #[liftSeeds21[2]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide)]
theorem checked667 : row667.checked bank667 = true := by decide +kernel

def row668 : ShortRow := ⟨36116316703, [5], true, [5434019316512, 5707697652272, 5707823481440, 5707687084553, 7906710340618, 7908254082184, 8008720524300], [519, 645], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (166, 2)]⟩
def bank668 : Array TriangleSevenLiftSeed := #[liftSeeds33[12]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide)]
theorem checked668 : row668.checked bank668 = true := by decide +kernel

def row669 : ShortRow := ⟨36116316711, [5], true, [7193347826784, 7193352004896, 7195361092656, 5707687084553, 7906710340618, 7908254082184, 8008720524300], [519, 645], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 3), (38, 3), (40, 4), (160, 5), (161, 5), (162, 5), (163, 5), (164, 5), (166, 5)]⟩
def bank669 : Array TriangleSevenLiftSeed := #[liftSeeds33[10]'(by decide), liftSeeds4[12]'(by decide), liftSeeds4[14]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked669 : row669.checked bank669 = true := by decide +kernel

def row670 : ShortRow := ⟨36116316719, [5], true, [5434019316512, 5707697652272, 5707823481440, 5707687084553, 7906710340618, 7908254082184, 8008720524300], [519, 645], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 5), (163, 1), (164, 5), (166, 2)]⟩
def bank670 : Array TriangleSevenLiftSeed := #[liftSeeds33[12]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked670 : row670.checked bank670 = true := by decide +kernel

def row671 : ShortRow := ⟨36116316727, [5], true, [7633042572576, 7906720908336, 7906846737504, 5707687084553, 7906710340618, 7908254082184, 8008720524300], [519, 645], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 2), (163, 1), (164, 5), (166, 2)]⟩
def bank671 : Array TriangleSevenLiftSeed := #[liftSeeds33[10]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked671 : row671.checked bank671 = true := by decide +kernel

def row672 : ShortRow := ⟨36122411559, [3, 4, 5, 6, 8], false, [5706045407809, 7193249400066, 7195361092656, 8008720524300, 7193249523072, 7193253455040, 5707687084553, 7193347826784, 7219516351760, 7906710340618, 8034987353156, 7193249399553, 7235626411032, 7905068663874], [519], [(17, 0), (18, 1), (19, 0), (20, 2), (21, 0), (22, 1), (33, 3), (34, 4), (35, 3), (36, 5), (37, 5), (38, 5), (40, 6), (72, 7), (80, 8), (136, 9), (144, 10), (145, 0), (146, 11), (147, 0), (148, 10), (149, 0), (150, 11), (160, 12), (161, 12), (162, 12), (163, 12), (164, 12), (165, 12), (166, 12), (168, 12), (260, 13), (264, 14), (288, 15), (292, 5), (296, 6), (320, 16), (328, 14)]⟩
def bank672 : Array TriangleSevenLiftSeed := #[liftSeeds2[25]'(by decide), liftSeeds3[9]'(by decide), liftSeeds19[25]'(by decide), liftSeeds4[12]'(by decide), liftSeeds4[14]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds6[1]'(by decide), liftSeeds6[12]'(by decide), liftSeeds32[16]'(by decide), liftSeeds8[12]'(by decide), liftSeeds7[21]'(by decide), liftSeeds25[11]'(by decide), liftSeeds27[8]'(by decide), liftSeeds33[20]'(by decide), liftSeeds9[23]'(by decide), liftSeeds28[5]'(by decide)]
theorem checked672 : row672.checked bank672 = true := by decide +kernel

def row673 : ShortRow := ⟨36122411567, [0, 4, 5, 6, 8], false, [5706045407809, 5707687821848, 5725439558528, 5707697652272, 7906710340618, 8034987353156, 7193249399553, 5707823481440, 5707687084553, 5854288577282, 5709333430976, 8053311832836, 5723797881616, 7905068663874, 8008720524300], [519], [(3, 0), (5, 1), (17, 2), (18, 3), (19, 2), (20, 4), (21, 2), (22, 3), (33, 5), (34, 6), (35, 5), (36, 7), (37, 5), (38, 6), (40, 8), (72, 9), (80, 10), (129, 11), (131, 12), (133, 13), (144, 14), (145, 2), (146, 3), (147, 2), (148, 13), (149, 2), (150, 3), (160, 15), (161, 5), (162, 15), (163, 5), (164, 15), (165, 5), (166, 15), (168, 15), (264, 16), (288, 17), (296, 17), (320, 18), (328, 16)]⟩
def bank673 : Array TriangleSevenLiftSeed := #[liftSeeds13[7]'(by decide), liftSeeds15[14]'(by decide), liftSeeds2[25]'(by decide), liftSeeds3[8]'(by decide), liftSeeds3[26]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds6[0]'(by decide), liftSeeds6[12]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds8[2]'(by decide), liftSeeds8[11]'(by decide), liftSeeds25[11]'(by decide), liftSeeds33[20]'(by decide), liftSeeds9[22]'(by decide), liftSeeds27[18]'(by decide)]
theorem checked673 : row673.checked bank673 = true := by decide +kernel

def row674 : ShortRow := ⟨36122411575, [4, 5, 6, 7, 8], false, [4994226144001, 7905068663874, 7906711077912, 7906720908336, 8008720524300, 7908356687040, 7193249400066, 7906846737504, 7924462814592, 5707687084553, 8034987353156, 7906710340618, 7922821137680, 5706045407809, 8053311833348], [519], [(17, 0), (18, 1), (19, 0), (20, 2), (21, 0), (22, 3), (33, 4), (34, 5), (35, 4), (36, 6), (37, 4), (38, 5), (40, 7), (72, 8), (80, 9), (129, 10), (130, 11), (131, 12), (132, 13), (133, 14), (134, 11), (136, 15), (144, 16), (145, 16), (146, 16), (147, 16), (148, 16), (149, 16), (150, 16), (160, 17), (161, 4), (162, 5), (163, 4), (164, 17), (165, 4), (166, 5), (168, 17), (264, 18), (288, 19), (296, 18), (320, 20), (328, 18)]⟩
def bank674 : Array TriangleSevenLiftSeed := #[liftSeeds2[25]'(by decide), liftSeeds3[9]'(by decide), liftSeeds3[23]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[12]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds7[25]'(by decide), liftSeeds25[4]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds25[11]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide), liftSeeds9[24]'(by decide)]
theorem checked674 : row674.checked bank674 = true := by decide +kernel

def row675 : ShortRow := ⟨36122412559, [3], true, [5707687084553, 5707687821848, 5707819303496, 7906710340618, 8008720524300, 5725439558528], [], [(8, 0), (40, 0), (136, 1), (168, 1), (264, 2), (296, 3)]⟩
def bank675 : Array TriangleSevenLiftSeed := #[liftSeeds17[14]'(by decide), liftSeeds32[17]'(by decide), liftSeeds9[18]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked675 : row675.checked bank675 = true := by decide +kernel

def row676 : ShortRow := ⟨36122412583, [3], true, [5707687084553, 5707819303496, 7235626411032, 7906710340618, 8008720524300, 7193249523072], [], [(8, 0), (40, 1), (136, 2), (168, 3), (264, 4), (296, 1)]⟩
def bank676 : Array TriangleSevenLiftSeed := #[liftSeeds17[15]'(by decide), liftSeeds5[7]'(by decide), liftSeeds32[16]'(by decide), liftSeeds25[11]'(by decide), liftSeeds33[20]'(by decide)]
theorem checked676 : row676.checked bank676 = true := by decide +kernel

def row677 : ShortRow := ⟨36122412591, [8], true, [5723797881616, 5724932064064, 5725439558528, 5854288577282, 7193249399553, 8053311832836], [], [(256, 0), (264, 1), (288, 2), (296, 2)]⟩
def bank677 : Array TriangleSevenLiftSeed := #[liftSeeds32[22]'(by decide), liftSeeds33[20]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked677 : row677.checked bank677 = true := by decide +kernel

def row678 : ShortRow := ⟨36122412599, [8], true, [4994226144001, 5723732755216, 5724932064064, 7193249400066, 7924462814592, 8053311833348], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank678 : Array TriangleSevenLiftSeed := #[liftSeeds32[22]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked678 : row678.checked bank678 = true := by decide +kernel

def row679 : ShortRow := ⟨36122415631, [3], true, [5707687084553, 5707687821848, 7467151991880, 7906710340618, 8008720524300, 5725439558528], [], [(8, 0), (40, 1), (136, 2), (168, 2), (264, 3), (296, 4)]⟩
def bank679 : Array TriangleSevenLiftSeed := #[liftSeeds17[16]'(by decide), liftSeeds22[13]'(by decide), liftSeeds32[17]'(by decide), liftSeeds9[18]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked679 : row679.checked bank679 = true := by decide +kernel

#print axioms checked340
#print axioms checked679

end RamseyC11.CliqueProfiles.SevenBitmap
end

section
namespace RamseyC11.CliqueProfiles.SevenBitmap

open RamseyC9 K6EarCores SixEarExtension RamseyC11.CliqueProfiles.Ear3Length7

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 8192

def row680 : ShortRow := ⟨36122415639, [3], true, [5707687084553, 7467151991880, 7906710340618, 7906711077912, 8008720524300, 7924462814592], [], [(8, 0), (40, 1), (136, 2), (168, 2), (264, 3), (296, 3)]⟩
def bank680 : Array TriangleSevenLiftSeed := #[liftSeeds17[17]'(by decide), liftSeeds22[14]'(by decide), liftSeeds32[13]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked680 : row680.checked bank680 = true := by decide +kernel

def row681 : ShortRow := ⟨36122415647, [8], true, [4994226144001, 5725439558528, 5854288577282, 7467085145408, 7486451647248, 8053311832836], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank681 : Array TriangleSevenLiftSeed := #[liftSeeds32[23]'(by decide), liftSeeds33[19]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked681 : row681.checked bank681 = true := by decide +kernel

def row682 : ShortRow := ⟨36122415655, [3], true, [5707687084553, 7235626411032, 7467151991880, 7906710340618, 8008720524300, 7193249523072], [], [(8, 0), (40, 1), (136, 2), (168, 3), (264, 4), (296, 1)]⟩
def bank682 : Array TriangleSevenLiftSeed := #[liftSeeds17[18]'(by decide), liftSeeds5[7]'(by decide), liftSeeds32[16]'(by decide), liftSeeds25[11]'(by decide), liftSeeds33[20]'(by decide)]
theorem checked682 : row682.checked bank682 = true := by decide +kernel

def row683 : ShortRow := ⟨36122415663, [8], true, [5725439558528, 5854288577282, 7193249399553, 7467085145408, 7486451647248, 8053311832836], [], [(256, 0), (264, 1), (288, 2), (296, 2)]⟩
def bank683 : Array TriangleSevenLiftSeed := #[liftSeeds32[24]'(by decide), liftSeeds33[20]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked683 : row683.checked bank683 = true := by decide +kernel

def row684 : ShortRow := ⟨36122415671, [8], true, [4994226144001, 7193249400066, 7467085145408, 7486451647760, 7924462814592, 8053311833348], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank684 : Array TriangleSevenLiftSeed := #[liftSeeds32[23]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked684 : row684.checked bank684 = true := by decide +kernel

def row685 : ShortRow := ⟨36122416655, [3], true, [5707687084553, 5707687821848, 5707819303496, 7906710340618, 8008720524300, 5725439558528], [], [(8, 0), (40, 1), (136, 2), (168, 2), (264, 0), (296, 3)]⟩
def bank685 : Array TriangleSevenLiftSeed := #[liftSeeds17[14]'(by decide), liftSeeds22[13]'(by decide), liftSeeds32[17]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked685 : row685.checked bank685 = true := by decide +kernel

def row686 : ShortRow := ⟨36122416663, [3], true, [5707687084553, 5707819303496, 7906710340618, 7906711077912, 8008720524300, 7924462814592], [], [(8, 0), (40, 1), (136, 2), (168, 2), (264, 3), (296, 3)]⟩
def bank686 : Array TriangleSevenLiftSeed := #[liftSeeds17[17]'(by decide), liftSeeds22[14]'(by decide), liftSeeds32[13]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked686 : row686.checked bank686 = true := by decide +kernel

def row687 : ShortRow := ⟨36122416671, [8], true, [4994226144001, 5724932064064, 5725439558528, 5854288577282, 7486451647248, 8053311832836], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank687 : Array TriangleSevenLiftSeed := #[liftSeeds32[23]'(by decide), liftSeeds33[19]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked687 : row687.checked bank687 = true := by decide +kernel

def row688 : ShortRow := ⟨36122416679, [3], true, [5707687084553, 5707819303496, 7235626411032, 7906710340618, 8008720524300, 7193249523072], [], [(8, 0), (40, 1), (136, 2), (168, 3), (264, 4), (296, 1)]⟩
def bank688 : Array TriangleSevenLiftSeed := #[liftSeeds17[18]'(by decide), liftSeeds5[7]'(by decide), liftSeeds32[16]'(by decide), liftSeeds25[11]'(by decide), liftSeeds33[20]'(by decide)]
theorem checked688 : row688.checked bank688 = true := by decide +kernel

def row689 : ShortRow := ⟨36122416687, [8], true, [5724932064064, 5725439558528, 5854288577282, 7193249399553, 7486451647248, 8053311832836], [], [(256, 0), (264, 1), (288, 2), (296, 2)]⟩
def bank689 : Array TriangleSevenLiftSeed := #[liftSeeds32[22]'(by decide), liftSeeds33[20]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked689 : row689.checked bank689 = true := by decide +kernel

def row690 : ShortRow := ⟨36122416695, [8], true, [4994226144001, 5723732755216, 5724932064064, 7193249400066, 7924462814592, 8053311833348], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank690 : Array TriangleSevenLiftSeed := #[liftSeeds32[22]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked690 : row690.checked bank690 = true := by decide +kernel

def row691 : ShortRow := ⟨36122417679, [3], true, [5707687084553, 5707687821848, 7906710340618, 7906842559560, 8008720524300, 5725439558528], [], [(8, 0), (40, 1), (136, 2), (168, 2), (264, 3), (296, 4)]⟩
def bank691 : Array TriangleSevenLiftSeed := #[liftSeeds17[16]'(by decide), liftSeeds21[31]'(by decide), liftSeeds32[17]'(by decide), liftSeeds8[30]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked691 : row691.checked bank691 = true := by decide +kernel

def row692 : ShortRow := ⟨36122417703, [3], true, [5707687084553, 7235626411032, 7906710340618, 7906842559560, 8008720524300, 7193249523072], [], [(8, 0), (40, 1), (136, 2), (168, 3), (264, 4), (296, 1)]⟩
def bank692 : Array TriangleSevenLiftSeed := #[liftSeeds17[18]'(by decide), liftSeeds5[7]'(by decide), liftSeeds32[16]'(by decide), liftSeeds25[11]'(by decide), liftSeeds33[20]'(by decide)]
theorem checked692 : row692.checked bank692 = true := by decide +kernel

def row693 : ShortRow := ⟨36122417711, [8], true, [5287428391696, 5725439558528, 5854288577282, 7193249399553, 7923955320128, 8053311832836], [], [(256, 0), (264, 1), (288, 2), (296, 2)]⟩
def bank693 : Array TriangleSevenLiftSeed := #[liftSeeds8[30]'(by decide), liftSeeds33[20]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked693 : row693.checked bank693 = true := by decide +kernel

def row694 : ShortRow := ⟨36122417719, [8], true, [4994226144001, 7193249400066, 7486451647760, 7923955320128, 7924462814592, 8053311833348], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank694 : Array TriangleSevenLiftSeed := #[liftSeeds8[31]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked694 : row694.checked bank694 = true := by decide +kernel

def row695 : ShortRow := ⟨36122444303, [1], true, [5854288577282, 7905068663874, 7906710340618, 5707697652272], [519], [(2, 0), (3, 0), (6, 0), (18, 1), (19, 1), (22, 1), (34, 2), (35, 3), (38, 2), (130, 4), (131, 4), (134, 5), (146, 1), (147, 1), (150, 1), (162, 2), (163, 3), (166, 2)]⟩
def bank695 : Array TriangleSevenLiftSeed := #[liftSeeds11[7]'(by decide), liftSeeds3[8]'(by decide), liftSeeds4[13]'(by decide), liftSeeds21[27]'(by decide), liftSeeds7[20]'(by decide), liftSeeds8[2]'(by decide)]
theorem checked695 : row695.checked bank695 = true := by decide +kernel

def row696 : ShortRow := ⟨36122935823, [8], true, [5723797881616, 5724301198112, 5725439558528, 5854288577282, 8053311832836, 5706045407809, 5707687084553], [], [(256, 0), (257, 0), (264, 1), (320, 0), (328, 2)]⟩
def bank696 : Array TriangleSevenLiftSeed := #[liftSeeds26[7]'(by decide), liftSeeds9[18]'(by decide), liftSeeds6[0]'(by decide)]
theorem checked696 : row696.checked bank696 = true := by decide +kernel

def row697 : ShortRow := ⟨36122968591, [3], true, [5707656364584, 5707687084553, 5707687821848, 5709230826120, 7906710340618, 8008720524300], [], [(8, 0), (72, 1), (264, 2), (328, 1)]⟩
def bank697 : Array TriangleSevenLiftSeed := #[liftSeeds30[15]'(by decide), liftSeeds6[0]'(by decide), liftSeeds26[7]'(by decide)]
theorem checked697 : row697.checked bank697 = true := by decide +kernel

def row698 : ShortRow := ⟨36124508687, [4], true, [5707687821848, 5707697652272, 5723797881616, 5706045407809, 5709333430976, 7905068663874, 8034987353156], [519], [(16, 0), (17, 1), (18, 2), (19, 2), (20, 3), (21, 3), (22, 2), (80, 0), (144, 4), (145, 4), (146, 2), (147, 2), (148, 5), (149, 5), (150, 2)]⟩
def bank698 : Array TriangleSevenLiftSeed := #[liftSeeds18[23]'(by decide), liftSeeds2[22]'(by decide), liftSeeds3[8]'(by decide), liftSeeds3[26]'(by decide), liftSeeds8[11]'(by decide), liftSeeds8[2]'(by decide)]
theorem checked698 : row698.checked bank698 = true := by decide +kernel

def row699 : ShortRow := ⟨36124508711, [4], true, [7195361092656, 7219516351760, 7235626411032, 5706045407809, 7193253455040, 7905068663874, 8034987353156], [519], [(16, 0), (17, 1), (18, 2), (19, 1), (20, 0), (21, 1), (22, 2), (80, 3), (144, 4), (145, 1), (146, 5), (147, 1), (148, 4), (149, 1), (150, 5)]⟩
def bank699 : Array TriangleSevenLiftSeed := #[liftSeeds18[24]'(by decide), liftSeeds2[25]'(by decide), liftSeeds3[9]'(by decide), liftSeeds6[12]'(by decide), liftSeeds8[12]'(by decide), liftSeeds7[21]'(by decide)]
theorem checked699 : row699.checked bank699 = true := by decide +kernel

def row700 : ShortRow := ⟨36124508719, [4], true, [5707687821848, 5707697652272, 5723797881616, 5706045407809, 5709333430976, 7905068663874, 8034987353156], [519], [(16, 0), (17, 1), (18, 2), (19, 1), (20, 3), (21, 1), (22, 2), (80, 4), (144, 5), (145, 1), (146, 2), (147, 1), (148, 6), (149, 1), (150, 2)]⟩
def bank700 : Array TriangleSevenLiftSeed := #[liftSeeds18[23]'(by decide), liftSeeds2[25]'(by decide), liftSeeds3[8]'(by decide), liftSeeds3[26]'(by decide), liftSeeds6[12]'(by decide), liftSeeds8[11]'(by decide), liftSeeds8[2]'(by decide)]
theorem checked700 : row700.checked bank700 = true := by decide +kernel

def row701 : ShortRow := ⟨36124508727, [4], true, [7906711077912, 7906720908336, 7922821137680, 5706045407809, 7905068663874, 7908356687040, 8034987353156], [519], [(16, 0), (17, 1), (18, 2), (19, 1), (20, 3), (21, 1), (22, 4), (80, 5), (144, 6), (145, 6), (146, 6), (147, 6), (148, 6), (149, 6), (150, 6)]⟩
def bank701 : Array TriangleSevenLiftSeed := #[liftSeeds18[24]'(by decide), liftSeeds2[25]'(by decide), liftSeeds3[9]'(by decide), liftSeeds3[23]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[12]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked701 : row701.checked bank701 = true := by decide +kernel

def row702 : ShortRow := ⟨36124541455, [4], true, [5707687821848, 5707697652272, 5723797881616, 5706045407809, 5709333430976, 7905068663874, 8034987353156], [519], [(16, 0), (17, 1), (18, 2), (19, 2), (20, 3), (21, 3), (22, 2), (80, 0), (144, 4), (145, 4), (146, 2), (147, 2), (148, 5), (149, 4), (150, 2)]⟩
def bank702 : Array TriangleSevenLiftSeed := #[liftSeeds18[23]'(by decide), liftSeeds2[22]'(by decide), liftSeeds3[8]'(by decide), liftSeeds3[26]'(by decide), liftSeeds8[11]'(by decide), liftSeeds8[2]'(by decide)]
theorem checked702 : row702.checked bank702 = true := by decide +kernel

def row703 : ShortRow := ⟨36130800143, [4], true, [5707687821848, 5707697652272, 5723797881616, 5706045407809, 5709333430976, 7905068663874, 8034987353156], [519], [(16, 0), (17, 1), (18, 2), (19, 2), (20, 3), (21, 3), (22, 2), (80, 0), (144, 4), (145, 4), (146, 2), (147, 2), (148, 5), (149, 5), (150, 2)]⟩
def bank703 : Array TriangleSevenLiftSeed := #[liftSeeds18[25]'(by decide), liftSeeds2[22]'(by decide), liftSeeds3[8]'(by decide), liftSeeds3[26]'(by decide), liftSeeds8[11]'(by decide), liftSeeds8[2]'(by decide)]
theorem checked703 : row703.checked bank703 = true := by decide +kernel

def row704 : ShortRow := ⟨36130800151, [4], true, [7906711077912, 7906720908336, 7922821137680, 5706045407809, 7905068663874, 7908356687040, 8034987353156], [519], [(16, 0), (17, 1), (18, 2), (19, 1), (20, 3), (21, 1), (22, 4), (80, 5), (144, 6), (145, 6), (146, 6), (147, 6), (148, 6), (149, 6), (150, 6)]⟩
def bank704 : Array TriangleSevenLiftSeed := #[liftSeeds18[21]'(by decide), liftSeeds2[21]'(by decide), liftSeeds3[5]'(by decide), liftSeeds3[23]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[11]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked704 : row704.checked bank704 = true := by decide +kernel

def row705 : ShortRow := ⟨36130800159, [4], true, [5707687821848, 5707697652272, 5723797881616, 5706045407809, 5709333430976, 7905068663874, 8034987353156], [519], [(16, 0), (17, 1), (18, 2), (19, 2), (20, 3), (21, 1), (22, 2), (80, 4), (144, 5), (145, 5), (146, 5), (147, 5), (148, 5), (149, 5), (150, 5)]⟩
def bank705 : Array TriangleSevenLiftSeed := #[liftSeeds18[21]'(by decide), liftSeeds2[21]'(by decide), liftSeeds3[8]'(by decide), liftSeeds3[26]'(by decide), liftSeeds6[11]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked705 : row705.checked bank705 = true := by decide +kernel

def row706 : ShortRow := ⟨36130800167, [4], true, [7195361092656, 7219516351760, 7235626411032, 5706045407809, 7193253455040, 7905068663874, 8034987353156], [519], [(16, 0), (17, 1), (18, 2), (19, 1), (20, 3), (21, 1), (22, 2), (80, 4), (144, 5), (145, 1), (146, 6), (147, 1), (148, 5), (149, 1), (150, 6)]⟩
def bank706 : Array TriangleSevenLiftSeed := #[liftSeeds18[26]'(by decide), liftSeeds2[25]'(by decide), liftSeeds3[9]'(by decide), liftSeeds19[24]'(by decide), liftSeeds6[12]'(by decide), liftSeeds8[12]'(by decide), liftSeeds7[21]'(by decide)]
theorem checked706 : row706.checked bank706 = true := by decide +kernel

def row707 : ShortRow := ⟨36130800175, [4], true, [5707687821848, 5707697652272, 5723797881616, 5706045407809, 5709333430976, 7905068663874, 8034987353156], [519], [(16, 0), (17, 1), (18, 2), (19, 1), (20, 3), (21, 1), (22, 2), (80, 4), (144, 5), (145, 1), (146, 2), (147, 1), (148, 6), (149, 1), (150, 2)]⟩
def bank707 : Array TriangleSevenLiftSeed := #[liftSeeds18[25]'(by decide), liftSeeds2[25]'(by decide), liftSeeds3[8]'(by decide), liftSeeds3[26]'(by decide), liftSeeds6[12]'(by decide), liftSeeds8[11]'(by decide), liftSeeds8[2]'(by decide)]
theorem checked707 : row707.checked bank707 = true := by decide +kernel

def row708 : ShortRow := ⟨36130800183, [4], true, [7906711077912, 7906720908336, 7922821137680, 5706045407809, 7905068663874, 7908356687040, 8034987353156], [519], [(16, 0), (17, 1), (18, 2), (19, 1), (20, 3), (21, 1), (22, 4), (80, 5), (144, 6), (145, 6), (146, 6), (147, 6), (148, 6), (149, 6), (150, 6)]⟩
def bank708 : Array TriangleSevenLiftSeed := #[liftSeeds18[21]'(by decide), liftSeeds2[25]'(by decide), liftSeeds3[9]'(by decide), liftSeeds3[23]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[12]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked708 : row708.checked bank708 = true := by decide +kernel

def row709 : ShortRow := ⟨36132897295, [4], true, [5707687821848, 5707697652272, 5723797881616, 5706045407809, 5709333430976, 7905068663874, 8034987353156], [519, 645], [(16, 0), (17, 1), (18, 2), (19, 2), (20, 3), (21, 3), (22, 2), (80, 0), (144, 4), (145, 4), (146, 2), (147, 2), (148, 5), (150, 2)]⟩
def bank709 : Array TriangleSevenLiftSeed := #[liftSeeds18[23]'(by decide), liftSeeds2[22]'(by decide), liftSeeds3[8]'(by decide), liftSeeds3[26]'(by decide), liftSeeds8[11]'(by decide), liftSeeds8[2]'(by decide)]
theorem checked709 : row709.checked bank709 = true := by decide +kernel

def row710 : ShortRow := ⟨36132897303, [4], true, [7906711077912, 7906720908336, 7922821137680, 5706045407809, 7905068663874, 7908356687040, 8034987353156], [519, 645], [(16, 0), (17, 1), (18, 2), (19, 1), (20, 3), (21, 1), (22, 4), (80, 5), (144, 6), (145, 6), (146, 6), (147, 6), (148, 6), (150, 6)]⟩
def bank710 : Array TriangleSevenLiftSeed := #[liftSeeds18[21]'(by decide), liftSeeds2[21]'(by decide), liftSeeds3[5]'(by decide), liftSeeds3[23]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[11]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked710 : row710.checked bank710 = true := by decide +kernel

def row711 : ShortRow := ⟨36132897311, [4], true, [5707687821848, 5707697652272, 5723797881616, 5706045407809, 5709333430976, 7905068663874, 8034987353156], [519, 645], [(16, 0), (17, 1), (18, 2), (19, 2), (20, 3), (21, 1), (22, 2), (80, 4), (144, 5), (145, 5), (146, 5), (147, 5), (148, 5), (150, 5)]⟩
def bank711 : Array TriangleSevenLiftSeed := #[liftSeeds18[21]'(by decide), liftSeeds2[21]'(by decide), liftSeeds3[8]'(by decide), liftSeeds3[26]'(by decide), liftSeeds6[11]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked711 : row711.checked bank711 = true := by decide +kernel

def row712 : ShortRow := ⟨36132897319, [4], true, [7195361092656, 7219516351760, 7235626411032, 5706045407809, 7193253455040, 7905068663874, 8034987353156], [519, 645], [(16, 0), (17, 1), (18, 2), (19, 1), (20, 3), (21, 1), (22, 2), (80, 4), (144, 5), (145, 1), (146, 6), (147, 1), (148, 5), (150, 6)]⟩
def bank712 : Array TriangleSevenLiftSeed := #[liftSeeds18[24]'(by decide), liftSeeds2[25]'(by decide), liftSeeds3[9]'(by decide), liftSeeds19[24]'(by decide), liftSeeds6[12]'(by decide), liftSeeds8[12]'(by decide), liftSeeds7[21]'(by decide)]
theorem checked712 : row712.checked bank712 = true := by decide +kernel

def row713 : ShortRow := ⟨36132897335, [4], true, [7906711077912, 7906720908336, 7922821137680, 5706045407809, 7905068663874, 7908356687040, 8034987353156], [519, 645], [(16, 0), (17, 1), (18, 2), (19, 1), (20, 3), (21, 1), (22, 4), (80, 5), (144, 6), (145, 6), (146, 6), (147, 6), (148, 6), (150, 6)]⟩
def bank713 : Array TriangleSevenLiftSeed := #[liftSeeds18[21]'(by decide), liftSeeds2[25]'(by decide), liftSeeds3[9]'(by decide), liftSeeds3[23]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[12]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked713 : row713.checked bank713 = true := by decide +kernel

def row714 : ShortRow := ⟨36139188775, [3, 4, 5, 6, 8], false, [5707687084553, 7193249400066, 7193253455040, 7195361092656, 8008720524300, 7193249399553, 7193347826784, 7193249523072, 7235626411032, 7906710340618, 7194319070496, 7236695958600], [519], [(17, 0), (18, 1), (19, 0), (20, 2), (21, 0), (22, 1), (33, 3), (34, 4), (35, 3), (36, 5), (37, 5), (38, 5), (40, 6), (65, 7), (66, 8), (67, 7), (68, 9), (69, 7), (70, 8), (80, 10), (81, 0), (82, 10), (83, 0), (84, 10), (85, 0), (86, 10), (136, 11), (144, 12), (145, 0), (146, 13), (147, 0), (148, 12), (149, 0), (150, 13), (160, 14), (161, 14), (162, 14), (163, 14), (164, 14), (165, 14), (166, 14), (168, 14), (260, 15), (264, 16), (272, 17), (276, 17), (320, 18), (324, 19), (336, 10), (340, 10)]⟩
def bank714 : Array TriangleSevenLiftSeed := #[liftSeeds2[25]'(by decide), liftSeeds3[9]'(by decide), liftSeeds19[26]'(by decide), liftSeeds4[12]'(by decide), liftSeeds4[14]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds5[15]'(by decide), liftSeeds23[7]'(by decide), liftSeeds23[13]'(by decide), liftSeeds6[12]'(by decide), liftSeeds32[16]'(by decide), liftSeeds8[12]'(by decide), liftSeeds7[21]'(by decide), liftSeeds25[11]'(by decide), liftSeeds27[9]'(by decide), liftSeeds33[20]'(by decide), liftSeeds33[2]'(by decide), liftSeeds28[7]'(by decide), liftSeeds33[5]'(by decide)]
theorem checked714 : row714.checked bank714 = true := by decide +kernel

def row715 : ShortRow := ⟨36139188783, [0, 1, 2, 3, 5, 7], false, [5706618274376, 5707697652272, 5725439558528, 5707687084553, 5854288577282, 5709333430976, 8008720524300, 5707823481440, 7193249399553, 7906710340618, 8053311832836, 5707687821848, 5724370010912], [519], [(3, 0), (5, 1), (6, 2), (17, 3), (18, 4), (19, 3), (20, 5), (21, 3), (22, 4), (33, 6), (34, 7), (35, 6), (36, 8), (37, 6), (38, 7), (40, 9), (65, 10), (66, 11), (67, 11), (68, 12), (69, 10), (70, 11), (81, 3), (82, 4), (83, 3), (84, 13), (85, 3), (86, 4), (129, 14), (130, 15), (131, 15), (132, 16), (133, 16), (134, 16), (136, 17), (144, 18), (145, 3), (146, 4), (147, 3), (148, 16), (149, 3), (150, 4), (160, 19), (161, 6), (162, 19), (163, 6), (164, 19), (165, 6), (166, 19), (168, 19), (264, 20)]⟩
def bank715 : Array TriangleSevenLiftSeed := #[liftSeeds13[8]'(by decide), liftSeeds15[15]'(by decide), liftSeeds30[2]'(by decide), liftSeeds2[25]'(by decide), liftSeeds3[8]'(by decide), liftSeeds3[26]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds5[15]'(by decide), liftSeeds5[16]'(by decide), liftSeeds23[9]'(by decide), liftSeeds6[12]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds8[2]'(by decide), liftSeeds32[17]'(by decide), liftSeeds8[11]'(by decide), liftSeeds25[11]'(by decide), liftSeeds33[20]'(by decide)]
theorem checked715 : row715.checked bank715 = true := by decide +kernel

def row716 : ShortRow := ⟨36139188791, [0, 3, 5, 6, 8], false, [4994226144001, 7905641530440, 7906720908336, 7193249400066, 7908356687040, 8008720524300, 5707687084553, 7906846737504, 7924462814592, 7906710340618, 8053311833348, 7906711077912, 7923393266976], [519], [(3, 0), (5, 1), (17, 2), (19, 2), (21, 2), (33, 3), (34, 4), (35, 3), (36, 5), (37, 3), (38, 4), (40, 6), (65, 7), (66, 8), (67, 7), (68, 9), (69, 7), (70, 9), (80, 10), (81, 7), (82, 10), (83, 7), (84, 9), (85, 7), (86, 9), (129, 11), (131, 12), (133, 13), (136, 14), (145, 15), (147, 15), (149, 15), (160, 16), (161, 3), (162, 4), (163, 3), (164, 16), (165, 3), (166, 4), (168, 16), (264, 17), (272, 18), (320, 19), (336, 18)]⟩
def bank716 : Array TriangleSevenLiftSeed := #[liftSeeds29[6]'(by decide), liftSeeds29[21]'(by decide), liftSeeds2[25]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds0[3]'(by decide), liftSeeds23[7]'(by decide), liftSeeds23[8]'(by decide), liftSeeds6[12]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds25[11]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds9[24]'(by decide)]
theorem checked716 : row716.checked bank716 = true := by decide +kernel

def row717 : ShortRow := ⟨36139450895, [7], true, [5709266584208, 5709333430976, 5725439558528, 5707620237857, 7906710340618, 8009790071820, 7906643493922, 5707687084553, 8026902832164], [519], [(128, 0), (129, 0), (130, 1), (131, 1), (132, 2), (133, 2), (134, 2), (136, 3), (160, 0), (168, 3)]⟩
def bank717 : Array TriangleSevenLiftSeed := #[liftSeeds24[8]'(by decide), liftSeeds7[20]'(by decide), liftSeeds8[2]'(by decide), liftSeeds32[17]'(by decide)]
theorem checked717 : row717.checked bank717 = true := by decide +kernel

def row718 : ShortRow := ⟨36139713039, [1], true, [5854288577282, 7906710340618, 5707697652272, 5709333430976, 5707823481440, 5709301973664], [519], [(2, 0), (3, 0), (6, 0), (18, 1), (19, 1), (22, 1), (34, 2), (35, 3), (38, 2), (66, 4), (67, 4), (70, 4), (82, 1), (83, 1), (86, 1), (130, 5), (131, 5), (134, 6), (146, 1), (147, 1), (150, 1)]⟩
def bank718 : Array TriangleSevenLiftSeed := #[liftSeeds1[1]'(by decide), liftSeeds3[8]'(by decide), liftSeeds4[13]'(by decide), liftSeeds21[27]'(by decide), liftSeeds5[16]'(by decide), liftSeeds7[20]'(by decide), liftSeeds8[2]'(by decide)]
theorem checked718 : row718.checked bank718 = true := by decide +kernel

def row719 : ShortRow := ⟨36139975183, [7], true, [5709266584208, 5709301973664, 5709333430976, 5725439558528, 5707687084553, 7906710340618, 8009790071820], [519], [(128, 0), (129, 0), (130, 1), (131, 1), (132, 2), (133, 2), (134, 2), (136, 3)]⟩
def bank719 : Array TriangleSevenLiftSeed := #[liftSeeds24[8]'(by decide), liftSeeds7[20]'(by decide), liftSeeds8[2]'(by decide), liftSeeds32[17]'(by decide)]
theorem checked719 : row719.checked bank719 = true := by decide +kernel

def row720 : ShortRow := ⟨36155965967, [4], true, [5707687821848, 5707697652272, 5723797881616, 5706045407809, 5709333430976, 7905068663874, 8034987353156], [519], [(16, 0), (17, 1), (18, 2), (19, 2), (20, 3), (21, 3), (22, 2), (80, 0), (144, 4), (145, 4), (146, 2), (147, 2), (148, 5), (149, 5), (150, 2)]⟩
def bank720 : Array TriangleSevenLiftSeed := #[liftSeeds18[27]'(by decide), liftSeeds2[22]'(by decide), liftSeeds3[8]'(by decide), liftSeeds3[26]'(by decide), liftSeeds8[11]'(by decide), liftSeeds8[2]'(by decide)]
theorem checked720 : row720.checked bank720 = true := by decide +kernel

def row721 : ShortRow := ⟨36172743183, [1, 3, 4, 6, 8], false, [5707194335824, 5707687084553, 5725439558528, 5707697652272, 5707823481440, 5854288577282, 8008720524300, 5709333430976, 8053311832836, 7906710340618, 5707687821848, 5724936241984], [519], [(3, 0), (6, 1), (17, 2), (18, 3), (19, 3), (20, 4), (21, 4), (22, 3), (34, 5), (35, 6), (38, 5), (40, 7), (65, 8), (66, 9), (67, 9), (68, 10), (69, 10), (70, 9), (72, 11), (130, 12), (131, 12), (134, 13), (136, 14), (144, 15), (145, 15), (146, 3), (147, 3), (148, 13), (149, 13), (150, 3), (162, 5), (163, 6), (166, 5), (168, 14), (257, 16), (264, 17), (272, 18), (273, 18), (288, 19), (289, 6), (296, 19)]⟩
def bank721 : Array TriangleSevenLiftSeed := #[liftSeeds13[9]'(by decide), liftSeeds16[21]'(by decide), liftSeeds19[9]'(by decide), liftSeeds3[8]'(by decide), liftSeeds3[26]'(by decide), liftSeeds4[13]'(by decide), liftSeeds21[27]'(by decide), liftSeeds22[19]'(by decide), liftSeeds22[31]'(by decide), liftSeeds5[16]'(by decide), liftSeeds23[9]'(by decide), liftSeeds6[0]'(by decide), liftSeeds7[20]'(by decide), liftSeeds8[2]'(by decide), liftSeeds32[17]'(by decide), liftSeeds8[11]'(by decide), liftSeeds26[28]'(by decide), liftSeeds9[18]'(by decide), liftSeeds33[1]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked721 : row721.checked bank721 = true := by decide +kernel

def row722 : ShortRow := ⟨36172743207, [0, 3, 4, 6, 8], false, [5707687084553, 7193249400066, 7193253455040, 7195361092656, 8008720524300, 7193249399553, 7193347826784, 7195392549968, 7193249523072, 7906710340618, 7193280980288, 7235626411032], [519], [(3, 0), (5, 1), (17, 2), (18, 3), (19, 2), (20, 4), (21, 2), (22, 3), (33, 5), (35, 5), (37, 6), (40, 7), (65, 8), (66, 9), (67, 8), (68, 10), (69, 8), (70, 9), (72, 11), (129, 12), (131, 13), (133, 12), (136, 14), (144, 15), (145, 2), (146, 13), (147, 2), (148, 15), (149, 2), (150, 13), (161, 16), (163, 16), (165, 16), (168, 16), (260, 17), (264, 18), (272, 19), (276, 19), (288, 20), (292, 6), (296, 7)]⟩
def bank722 : Array TriangleSevenLiftSeed := #[liftSeeds13[10]'(by decide), liftSeeds15[16]'(by decide), liftSeeds2[25]'(by decide), liftSeeds3[9]'(by decide), liftSeeds19[27]'(by decide), liftSeeds4[12]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds5[15]'(by decide), liftSeeds23[7]'(by decide), liftSeeds23[14]'(by decide), liftSeeds6[1]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds32[16]'(by decide), liftSeeds8[12]'(by decide), liftSeeds25[11]'(by decide), liftSeeds27[10]'(by decide), liftSeeds33[20]'(by decide), liftSeeds33[2]'(by decide), liftSeeds9[23]'(by decide)]
theorem checked722 : row722.checked bank722 = true := by decide +kernel

def row723 : ShortRow := ⟨36172743215, [0], true, [5707687084553, 7193249399553, 5707194335824, 5707697652272, 5707823481440, 5709333430976], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 3), (21, 3), (33, 4), (35, 4), (37, 4), (65, 5), (67, 6), (69, 5), (129, 7), (131, 8), (133, 9), (145, 3), (147, 3), (149, 3), (161, 4), (163, 4), (165, 4)]⟩
def bank723 : Array TriangleSevenLiftSeed := #[liftSeeds10[19]'(by decide), liftSeeds13[9]'(by decide), liftSeeds15[16]'(by decide), liftSeeds2[25]'(by decide), liftSeeds21[27]'(by decide), liftSeeds5[15]'(by decide), liftSeeds5[16]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds8[2]'(by decide)]
theorem checked723 : row723.checked bank723 = true := by decide +kernel

def row724 : ShortRow := ⟨36172743223, [0], true, [4994226144001, 5707687084553, 7906217591888, 7906720908336, 7906846737504, 7908356687040], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 3), (21, 3), (33, 4), (35, 4), (37, 4), (65, 5), (67, 5), (69, 5), (129, 6), (131, 7), (133, 8), (145, 9), (147, 9), (149, 9), (161, 4), (163, 4), (165, 4)]⟩
def bank724 : Array TriangleSevenLiftSeed := #[liftSeeds0[20]'(by decide), liftSeeds1[3]'(by decide), liftSeeds1[6]'(by decide), liftSeeds2[25]'(by decide), liftSeeds0[1]'(by decide), liftSeeds0[3]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked724 : row724.checked bank724 = true := by decide +kernel

def row725 : ShortRow := ⟨36172743247, [1], true, [5854288577282, 7906710340618, 5707194335824, 5707697652272, 5707823481440, 5709333430976], [519], [(2, 0), (3, 1), (6, 2), (18, 3), (19, 3), (22, 3), (34, 4), (35, 5), (38, 4), (66, 6), (67, 6), (70, 6), (130, 7), (131, 7), (134, 8), (146, 3), (147, 3), (150, 3), (162, 4), (163, 5), (166, 4)]⟩
def bank725 : Array TriangleSevenLiftSeed := #[liftSeeds11[8]'(by decide), liftSeeds12[26]'(by decide), liftSeeds16[18]'(by decide), liftSeeds3[8]'(by decide), liftSeeds4[13]'(by decide), liftSeeds21[27]'(by decide), liftSeeds5[16]'(by decide), liftSeeds7[20]'(by decide), liftSeeds8[2]'(by decide)]
theorem checked725 : row725.checked bank725 = true := by decide +kernel

def row726 : ShortRow := ⟨36172743463, [0], true, [5707687084553, 7193249399553, 7193253455040, 7195361092656, 7193347826784, 7195392549968], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 3), (21, 3), (33, 4), (35, 4), (37, 5), (65, 6), (67, 6), (69, 6), (129, 7), (131, 8), (133, 7), (145, 3), (147, 3), (149, 3), (161, 9), (163, 9), (165, 9)]⟩
def bank726 : Array TriangleSevenLiftSeed := #[liftSeeds10[20]'(by decide), liftSeeds12[27]'(by decide), liftSeeds15[3]'(by decide), liftSeeds2[25]'(by decide), liftSeeds4[12]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[15]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked726 : row726.checked bank726 = true := by decide +kernel

def row727 : ShortRow := ⟨36172744207, [1], true, [5854288577282, 7906710340618, 5707194335824, 5707697652272, 5707823481440, 5709333430976], [519], [(2, 0), (3, 1), (6, 2), (18, 3), (19, 3), (22, 3), (34, 4), (35, 5), (38, 4), (66, 6), (67, 6), (70, 6), (130, 7), (131, 7), (134, 8), (146, 3), (147, 3), (150, 3), (162, 4), (163, 5), (166, 4)]⟩
def bank727 : Array TriangleSevenLiftSeed := #[liftSeeds11[9]'(by decide), liftSeeds12[28]'(by decide), liftSeeds16[21]'(by decide), liftSeeds3[8]'(by decide), liftSeeds4[13]'(by decide), liftSeeds21[27]'(by decide), liftSeeds5[16]'(by decide), liftSeeds7[20]'(by decide), liftSeeds8[2]'(by decide)]
theorem checked727 : row727.checked bank727 = true := by decide +kernel

def row728 : ShortRow := ⟨36172744231, [8], true, [7193249399553, 7193249400066, 7193249523072, 7193280980288, 7195463697168, 8008720524300], [], [(256, 0), (260, 0), (264, 1), (288, 2), (292, 3), (296, 4)]⟩
def bank728 : Array TriangleSevenLiftSeed := #[liftSeeds26[8]'(by decide), liftSeeds33[20]'(by decide), liftSeeds9[23]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide)]
theorem checked728 : row728.checked bank728 = true := by decide +kernel

def row729 : ShortRow := ⟨36172744239, [8], true, [5724936241984, 5725439558528, 5854288577282, 7193249399553, 7195463697168, 8053311832836], [], [(256, 0), (264, 1), (288, 2), (296, 2)]⟩
def bank729 : Array TriangleSevenLiftSeed := #[liftSeeds26[8]'(by decide), liftSeeds33[20]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked729 : row729.checked bank729 = true := by decide +kernel

def row730 : ShortRow := ⟨36172744247, [8], true, [4994226144001, 4996440441616, 7193249400066, 7923959498048, 7924462814592, 8053311833348], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank730 : Array TriangleSevenLiftSeed := #[liftSeeds25[27]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked730 : row730.checked bank730 = true := by decide +kernel

def row731 : ShortRow := ⟨36172744271, [1], true, [5854288577282, 7906710340618, 5707194335824, 5707697652272, 5707823481440, 5709333430976], [519], [(2, 0), (3, 1), (6, 2), (18, 3), (19, 3), (22, 3), (34, 4), (35, 5), (38, 4), (66, 6), (67, 6), (70, 6), (130, 7), (131, 7), (134, 8), (146, 3), (147, 3), (150, 3), (162, 4), (163, 5), (166, 4)]⟩
def bank731 : Array TriangleSevenLiftSeed := #[liftSeeds11[8]'(by decide), liftSeeds12[26]'(by decide), liftSeeds16[18]'(by decide), liftSeeds3[8]'(by decide), liftSeeds4[13]'(by decide), liftSeeds21[27]'(by decide), liftSeeds5[16]'(by decide), liftSeeds7[20]'(by decide), liftSeeds8[2]'(by decide)]
theorem checked731 : row731.checked bank731 = true := by decide +kernel

def row732 : ShortRow := ⟨36172747279, [8], true, [5724936241984, 5725439558528, 5854288577282, 7486451647248, 8053311832836, 5707687084553], [], [(256, 0), (257, 0), (264, 1), (288, 2), (289, 3), (296, 2)]⟩
def bank732 : Array TriangleSevenLiftSeed := #[liftSeeds26[9]'(by decide), liftSeeds9[18]'(by decide), liftSeeds9[22]'(by decide), liftSeeds21[27]'(by decide)]
theorem checked732 : row732.checked bank732 = true := by decide +kernel

def row733 : ShortRow := ⟨36172747287, [8], true, [4994226144001, 7486451647760, 7923959498048, 7924462814592, 8053311833348, 7906710340618], [], [(256, 0), (258, 1), (264, 2), (288, 3), (290, 4), (296, 2)]⟩
def bank733 : Array TriangleSevenLiftSeed := #[liftSeeds26[10]'(by decide), liftSeeds9[7]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked733 : row733.checked bank733 = true := by decide +kernel

def row734 : ShortRow := ⟨36172747295, [8], true, [4994226144001, 5724936241984, 5725439558528, 5854288577282, 7486451647248, 8053311832836], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank734 : Array TriangleSevenLiftSeed := #[liftSeeds26[9]'(by decide), liftSeeds33[19]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked734 : row734.checked bank734 = true := by decide +kernel

def row735 : ShortRow := ⟨36172747303, [0], true, [5707687084553, 7193249399553, 7193253455040, 7195361092656, 7193347826784, 7195392549968], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 3), (21, 3), (33, 4), (35, 4), (37, 5), (65, 6), (67, 6), (69, 6), (129, 7), (131, 8), (133, 7), (145, 3), (147, 3), (149, 3), (161, 9), (163, 9), (165, 9)]⟩
def bank735 : Array TriangleSevenLiftSeed := #[liftSeeds10[21]'(by decide), liftSeeds13[10]'(by decide), liftSeeds15[16]'(by decide), liftSeeds2[25]'(by decide), liftSeeds4[12]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[15]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked735 : row735.checked bank735 = true := by decide +kernel

def row736 : ShortRow := ⟨36172747311, [8], true, [5724936241984, 5725439558528, 5854288577282, 7193249399553, 7486451647248, 8053311832836], [], [(256, 0), (264, 1), (288, 2), (296, 2)]⟩
def bank736 : Array TriangleSevenLiftSeed := #[liftSeeds26[9]'(by decide), liftSeeds33[20]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked736 : row736.checked bank736 = true := by decide +kernel

def row737 : ShortRow := ⟨36172747319, [8], true, [4994226144001, 7193249400066, 7486451647760, 7923959498048, 7924462814592, 8053311833348], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank737 : Array TriangleSevenLiftSeed := #[liftSeeds26[10]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked737 : row737.checked bank737 = true := by decide +kernel

def row738 : ShortRow := ⟨36172747559, [0], true, [5707687084553, 7193249399553, 7193253455040, 7195361092656, 7193347826784, 7195392549968], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 3), (21, 3), (33, 4), (35, 4), (37, 5), (65, 6), (67, 6), (69, 6), (129, 7), (131, 8), (133, 7), (145, 3), (147, 3), (149, 3), (161, 9), (163, 9), (165, 9)]⟩
def bank738 : Array TriangleSevenLiftSeed := #[liftSeeds10[20]'(by decide), liftSeeds12[27]'(by decide), liftSeeds15[3]'(by decide), liftSeeds2[25]'(by decide), liftSeeds4[12]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[15]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked738 : row738.checked bank738 = true := by decide +kernel

def row739 : ShortRow := ⟨36172748303, [8], true, [5724936241984, 5725439558528, 5854288577282, 7486451647248, 8053311832836, 5707687084553], [], [(256, 0), (257, 0), (264, 0), (288, 1), (289, 2), (296, 1)]⟩
def bank739 : Array TriangleSevenLiftSeed := #[liftSeeds26[9]'(by decide), liftSeeds9[22]'(by decide), liftSeeds21[27]'(by decide)]
theorem checked739 : row739.checked bank739 = true := by decide +kernel

def row740 : ShortRow := ⟨36172748311, [8], true, [4994226144001, 4996440441616, 7923959498048, 7924462814592, 8053311833348, 7906710340618], [], [(256, 0), (258, 1), (264, 2), (288, 3), (290, 4), (296, 2)]⟩
def bank740 : Array TriangleSevenLiftSeed := #[liftSeeds25[27]'(by decide), liftSeeds9[7]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked740 : row740.checked bank740 = true := by decide +kernel

def row741 : ShortRow := ⟨36172748319, [8], true, [4994226144001, 5724936241984, 5725439558528, 5854288577282, 7486451647248, 8053311832836], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank741 : Array TriangleSevenLiftSeed := #[liftSeeds26[9]'(by decide), liftSeeds33[19]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked741 : row741.checked bank741 = true := by decide +kernel

def row742 : ShortRow := ⟨36172748327, [8], true, [7193249399553, 7193249400066, 7193249523072, 7193280980288, 7195463697168, 8008720524300], [], [(256, 0), (260, 1), (264, 2), (288, 3), (292, 4), (296, 5)]⟩
def bank742 : Array TriangleSevenLiftSeed := #[liftSeeds26[8]'(by decide), liftSeeds27[4]'(by decide), liftSeeds33[20]'(by decide), liftSeeds9[23]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide)]
theorem checked742 : row742.checked bank742 = true := by decide +kernel

def row743 : ShortRow := ⟨36172748335, [8], true, [5724936241984, 5725439558528, 5854288577282, 7193249399553, 7486451647248, 8053311832836], [], [(256, 0), (264, 1), (288, 2), (296, 2)]⟩
def bank743 : Array TriangleSevenLiftSeed := #[liftSeeds26[9]'(by decide), liftSeeds33[20]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked743 : row743.checked bank743 = true := by decide +kernel

def row744 : ShortRow := ⟨36172748343, [8], true, [4994226144001, 4996440441616, 7193249400066, 7923959498048, 7924462814592, 8053311833348], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank744 : Array TriangleSevenLiftSeed := #[liftSeeds25[27]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked744 : row744.checked bank744 = true := by decide +kernel

def row745 : ShortRow := ⟨36172749327, [8], true, [5287428391696, 5724936241984, 5725439558528, 5854288577282, 8053311832836, 5707687084553], [], [(256, 0), (257, 0), (264, 0), (288, 1), (289, 2), (296, 1)]⟩
def bank745 : Array TriangleSevenLiftSeed := #[liftSeeds9[0]'(by decide), liftSeeds9[22]'(by decide), liftSeeds21[27]'(by decide)]
theorem checked745 : row745.checked bank745 = true := by decide +kernel

def row746 : ShortRow := ⟨36172749351, [8], true, [7193249399553, 7193249400066, 7193249523072, 7193280980288, 7195463697680, 8008720524300], [], [(256, 0), (260, 1), (264, 2), (288, 3), (292, 4), (296, 5)]⟩
def bank746 : Array TriangleSevenLiftSeed := #[liftSeeds32[25]'(by decide), liftSeeds27[4]'(by decide), liftSeeds33[20]'(by decide), liftSeeds9[23]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide)]
theorem checked746 : row746.checked bank746 = true := by decide +kernel

def row747 : ShortRow := ⟨36172749359, [8], true, [5287428391696, 5724936241984, 5725439558528, 5854288577282, 7193249399553, 8053311832836], [], [(256, 0), (264, 1), (288, 2), (296, 2)]⟩
def bank747 : Array TriangleSevenLiftSeed := #[liftSeeds9[0]'(by decide), liftSeeds33[20]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked747 : row747.checked bank747 = true := by decide +kernel

def row748 : ShortRow := ⟨36172749367, [8], true, [4994226144001, 7193249400066, 7486451647760, 7923959498048, 7924462814592, 8053311833348], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank748 : Array TriangleSevenLiftSeed := #[liftSeeds25[29]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked748 : row748.checked bank748 = true := by decide +kernel

def row749 : ShortRow := ⟨36174840335, [1, 3, 4, 6, 8], false, [5707194335824, 5707687084553, 5725439558528, 5707697652272, 5707823481440, 5854288577282, 8008720524300, 5709333430976, 8053311832836, 7906710340618, 5723225260808, 5707687821848, 5724936241984], [519], [(3, 0), (6, 1), (17, 2), (18, 3), (19, 3), (20, 4), (21, 4), (22, 3), (34, 5), (35, 6), (38, 5), (40, 7), (65, 8), (66, 9), (67, 9), (68, 10), (69, 10), (70, 9), (72, 11), (130, 12), (131, 12), (134, 13), (136, 14), (144, 15), (145, 15), (146, 3), (147, 3), (148, 13), (149, 13), (150, 3), (162, 5), (163, 6), (166, 5), (168, 14), (257, 16), (272, 17), (273, 17), (288, 18), (289, 6)]⟩
def bank749 : Array TriangleSevenLiftSeed := #[liftSeeds13[9]'(by decide), liftSeeds16[21]'(by decide), liftSeeds19[9]'(by decide), liftSeeds3[8]'(by decide), liftSeeds3[26]'(by decide), liftSeeds4[13]'(by decide), liftSeeds21[27]'(by decide), liftSeeds22[17]'(by decide), liftSeeds22[31]'(by decide), liftSeeds5[16]'(by decide), liftSeeds23[9]'(by decide), liftSeeds6[0]'(by decide), liftSeeds7[20]'(by decide), liftSeeds8[2]'(by decide), liftSeeds32[17]'(by decide), liftSeeds8[11]'(by decide), liftSeeds26[28]'(by decide), liftSeeds33[1]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked749 : row749.checked bank749 = true := by decide +kernel

def row750 : ShortRow := ⟨36174840399, [1], true, [5854288577282, 7906710340618, 5707194335824, 5707697652272, 5707823481440, 5709333430976], [519], [(2, 0), (3, 1), (6, 2), (18, 3), (19, 3), (22, 3), (34, 4), (35, 5), (38, 4), (66, 6), (67, 6), (70, 6), (130, 7), (131, 7), (134, 8), (146, 3), (147, 3), (150, 3), (162, 4), (163, 5), (166, 4)]⟩
def bank750 : Array TriangleSevenLiftSeed := #[liftSeeds11[8]'(by decide), liftSeeds12[26]'(by decide), liftSeeds16[18]'(by decide), liftSeeds3[8]'(by decide), liftSeeds4[13]'(by decide), liftSeeds21[27]'(by decide), liftSeeds5[16]'(by decide), liftSeeds7[20]'(by decide), liftSeeds8[2]'(by decide)]
theorem checked750 : row750.checked bank750 = true := by decide +kernel

def row751 : ShortRow := ⟨36181131815, [0, 3, 4, 6, 8], false, [5707687084553, 7193249400066, 7193253455040, 7195361092656, 8008720524300, 7193249399553, 7193347826784, 7195392549968, 7193249523072, 7906710340618, 7760109708552, 7193280980288, 7235626411032], [519], [(3, 0), (5, 1), (17, 2), (18, 3), (19, 2), (20, 4), (21, 2), (22, 3), (33, 5), (35, 5), (37, 6), (40, 7), (65, 8), (66, 9), (67, 8), (68, 10), (69, 8), (70, 9), (72, 11), (129, 12), (131, 13), (133, 12), (136, 14), (144, 15), (145, 2), (146, 13), (147, 2), (148, 15), (149, 2), (150, 13), (161, 16), (163, 16), (165, 16), (168, 16), (260, 17), (272, 18), (276, 18), (288, 19), (292, 6)]⟩
def bank751 : Array TriangleSevenLiftSeed := #[liftSeeds13[10]'(by decide), liftSeeds15[16]'(by decide), liftSeeds2[25]'(by decide), liftSeeds3[9]'(by decide), liftSeeds19[24]'(by decide), liftSeeds4[12]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds5[15]'(by decide), liftSeeds23[7]'(by decide), liftSeeds23[14]'(by decide), liftSeeds6[1]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds32[16]'(by decide), liftSeeds8[12]'(by decide), liftSeeds25[11]'(by decide), liftSeeds27[10]'(by decide), liftSeeds33[2]'(by decide), liftSeeds9[23]'(by decide)]
theorem checked751 : row751.checked bank751 = true := by decide +kernel

def row752 : ShortRow := ⟨36181132071, [0], true, [5707687084553, 7193249399553, 7193253455040, 7195361092656, 7193347826784, 7195392549968], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 3), (21, 3), (33, 4), (35, 4), (37, 5), (65, 6), (67, 6), (69, 6), (129, 7), (131, 8), (133, 7), (145, 3), (147, 3), (149, 3), (161, 9), (163, 9), (165, 9)]⟩
def bank752 : Array TriangleSevenLiftSeed := #[liftSeeds10[20]'(by decide), liftSeeds12[27]'(by decide), liftSeeds15[3]'(by decide), liftSeeds2[25]'(by decide), liftSeeds4[12]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[15]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked752 : row752.checked bank752 = true := by decide +kernel

def row753 : ShortRow := ⟨36189520399, [8], true, [5723797881616, 5724936241984, 5725439558528, 5854288577282, 8053311832836, 5707687084553], [], [(256, 0), (257, 1), (264, 2), (288, 3), (289, 4), (296, 3)]⟩
def bank753 : Array TriangleSevenLiftSeed := #[liftSeeds26[11]'(by decide), liftSeeds26[28]'(by decide), liftSeeds9[18]'(by decide), liftSeeds9[22]'(by decide), liftSeeds21[27]'(by decide)]
theorem checked753 : row753.checked bank753 = true := by decide +kernel

def row754 : ShortRow := ⟨36189520423, [8], true, [7193249399553, 7193249400066, 7193249523072, 7193280980288, 7219516351760, 8008720524300], [], [(256, 0), (260, 0), (264, 1), (288, 2), (292, 3), (296, 4)]⟩
def bank754 : Array TriangleSevenLiftSeed := #[liftSeeds26[12]'(by decide), liftSeeds33[20]'(by decide), liftSeeds9[23]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide)]
theorem checked754 : row754.checked bank754 = true := by decide +kernel

def row755 : ShortRow := ⟨35568862007, [5], true, [4994328748832, 7906720908336, 7906846737504, 7906710340105, 7906710340618, 7908254081672], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank755 : Array TriangleSevenLiftSeed := #[liftSeeds31[14]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds22[8]'(by decide), liftSeeds8[15]'(by decide)]
theorem checked755 : row755.checked bank755 = true := by decide +kernel

def row756 : ShortRow := ⟨35568862103, [8], true, [4994226144001, 4994328748832, 7339850892552, 7924462814592, 8053311833348], [], [(256, 0), (258, 1), (272, 2), (274, 2), (320, 3), (322, 3), (336, 2), (338, 2)]⟩
def bank756 : Array TriangleSevenLiftSeed := #[liftSeeds25[22]'(by decide), liftSeeds9[8]'(by decide), liftSeeds32[30]'(by decide), liftSeeds9[25]'(by decide)]
theorem checked756 : row756.checked bank756 = true := by decide +kernel

def row757 : ShortRow := ⟨35568894519, [3, 4, 5, 6, 8], false, [4994226144001, 7906710340618, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906846737504, 7906711077912, 7193249400066, 7924462814592, 7633042572576], [519], [(12, 0), (17, 1), (18, 2), (19, 3), (20, 4), (21, 5), (22, 6), (33, 7), (34, 8), (35, 7), (36, 9), (37, 7), (38, 8), (40, 10), (44, 11), (65, 12), (66, 13), (67, 12), (68, 14), (69, 12), (70, 14), (72, 15), (76, 14), (80, 16), (81, 12), (82, 17), (83, 12), (84, 14), (85, 12), (86, 14), (136, 18), (140, 18), (144, 19), (145, 19), (146, 19), (147, 19), (148, 19), (149, 19), (150, 19), (160, 20), (161, 7), (162, 8), (163, 7), (164, 20), (165, 7), (166, 8), (168, 18), (172, 18), (264, 21), (272, 22), (320, 23), (328, 21), (336, 22)]⟩
def bank757 : Array TriangleSevenLiftSeed := #[liftSeeds1[19]'(by decide), liftSeeds2[17]'(by decide), liftSeeds3[2]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[20]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[20]'(by decide), liftSeeds5[2]'(by decide), liftSeeds31[29]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[17]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[2]'(by decide), liftSeeds6[16]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds8[21]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds9[24]'(by decide)]
theorem checked757 : row757.checked bank757 = true := by decide +kernel

def row758 : ShortRow := ⟨35568894615, [0, 3, 4, 6, 8], false, [4994226144001, 7906710340618, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906846737504, 7906711077912, 7924462814592, 7906720785448, 7633042572576], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (18, 4), (19, 5), (20, 6), (21, 7), (22, 8), (33, 9), (35, 9), (37, 9), (65, 10), (66, 11), (67, 10), (68, 12), (69, 10), (70, 12), (72, 13), (76, 12), (80, 14), (81, 10), (82, 15), (83, 10), (84, 12), (85, 10), (86, 12), (129, 16), (131, 17), (133, 18), (136, 19), (140, 19), (144, 20), (145, 20), (146, 20), (147, 20), (148, 20), (149, 20), (150, 20), (161, 9), (163, 9), (165, 9), (258, 21), (264, 22), (272, 23), (274, 23), (320, 24), (322, 24), (328, 22), (336, 23), (338, 23)]⟩
def bank758 : Array TriangleSevenLiftSeed := #[liftSeeds12[6]'(by decide), liftSeeds14[12]'(by decide), liftSeeds1[19]'(by decide), liftSeeds2[17]'(by decide), liftSeeds3[2]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[20]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[18]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[9]'(by decide), liftSeeds6[16]'(by decide), liftSeeds7[1]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds32[28]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds9[25]'(by decide)]
theorem checked758 : row758.checked bank758 = true := by decide +kernel

def row759 : ShortRow := ⟨35568894647, [5], true, [7633042572576, 7906720785448, 7906720908336, 7906846737504], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (160, 4), (161, 1), (162, 2), (163, 1), (164, 4), (165, 1), (166, 2)]⟩
def bank759 : Array TriangleSevenLiftSeed := #[liftSeeds20[4]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[15]'(by decide), liftSeeds8[21]'(by decide)]
theorem checked759 : row759.checked bank759 = true := by decide +kernel

def row760 : ShortRow := ⟨35568894751, [0, 1, 3, 4, 6, 8], false, [4994226144001, 7906710340618, 7906720907824, 7908356686528, 8053311832836, 7906710340105, 7906846736992, 7906711077400, 5854288577282, 7339850892040, 7924462814080, 7633042572064], [519], [(3, 0), (5, 1), (6, 2), (12, 3), (17, 4), (18, 5), (19, 6), (20, 7), (21, 8), (22, 9), (33, 10), (34, 11), (35, 10), (37, 10), (38, 11), (40, 12), (44, 13), (65, 14), (66, 15), (67, 14), (68, 16), (69, 14), (70, 16), (72, 17), (76, 16), (80, 18), (81, 14), (82, 15), (83, 14), (84, 16), (85, 14), (86, 16), (129, 19), (130, 20), (131, 21), (133, 22), (134, 23), (136, 24), (140, 24), (144, 25), (145, 25), (146, 25), (147, 25), (148, 25), (149, 25), (150, 25), (161, 10), (162, 11), (163, 10), (165, 10), (166, 11), (168, 24), (172, 24), (272, 26), (320, 27), (336, 26)]⟩
def bank760 : Array TriangleSevenLiftSeed := #[liftSeeds28[27]'(by decide), liftSeeds14[11]'(by decide), liftSeeds16[9]'(by decide), liftSeeds1[19]'(by decide), liftSeeds2[17]'(by decide), liftSeeds3[2]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[20]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds5[2]'(by decide), liftSeeds31[29]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[16]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[9]'(by decide), liftSeeds7[1]'(by decide), liftSeeds7[16]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds32[30]'(by decide), liftSeeds9[26]'(by decide)]
theorem checked760 : row760.checked bank760 = true := by decide +kernel

def row761 : ShortRow := ⟨35568894775, [7], true, [7908356687040, 7924462814592, 7906710340105, 7906720908336, 7906710340618, 7906711077912], [519], [(128, 0), (129, 1), (130, 2), (131, 3), (132, 0), (133, 4), (134, 5), (136, 6), (140, 6), (144, 7), (145, 7), (146, 7), (147, 7), (148, 7), (149, 7), (150, 7), (160, 8), (161, 9), (162, 10), (163, 9), (164, 8), (165, 9), (166, 10), (168, 6), (172, 6)]⟩
def bank761 : Array TriangleSevenLiftSeed := #[liftSeeds23[29]'(by decide), liftSeeds7[1]'(by decide), liftSeeds7[16]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds8[21]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked761 : row761.checked bank761 = true := by decide +kernel

def row762 : ShortRow := ⟨35568894871, [7], true, [7908356687040, 7924462814592, 7906710340105, 7906720908336, 7906710340618, 7906711077912, 7906720785448], [519, 534], [(128, 0), (129, 1), (130, 2), (131, 3), (132, 0), (133, 4), (134, 5), (136, 6), (140, 6), (144, 7), (145, 7), (146, 7), (147, 7), (148, 7), (149, 7), (160, 8), (161, 9), (162, 10), (163, 9), (164, 8), (165, 9), (166, 10)]⟩
def bank762 : Array TriangleSevenLiftSeed := #[liftSeeds6[18]'(by decide), liftSeeds7[1]'(by decide), liftSeeds7[16]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds8[21]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked762 : row762.checked bank762 = true := by decide +kernel

def row763 : ShortRow := ⟨35568896535, [4], true, [7906711077912, 7906720908336, 4994226144001, 7908356687040, 8053311833348, 7924462814592], [519], [(16, 0), (17, 0), (18, 0), (19, 1), (20, 0), (21, 2), (22, 3), (80, 0), (81, 4), (82, 5), (83, 4), (84, 6), (85, 4), (86, 6), (144, 7), (145, 7), (146, 7), (147, 7), (148, 7), (149, 7), (150, 7), (272, 8), (274, 8), (336, 8), (338, 8)]⟩
def bank763 : Array TriangleSevenLiftSeed := #[liftSeeds1[29]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[16]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[7]'(by decide), liftSeeds32[30]'(by decide)]
theorem checked763 : row763.checked bank763 = true := by decide +kernel

def row764 : ShortRow := ⟨35568896663, [7], true, [7908356687040, 7924462814592, 7906710340105, 7906720908336, 7906710340618, 7906711077912, 7906720785448], [519], [(128, 0), (129, 1), (130, 2), (131, 3), (132, 4), (133, 5), (134, 6), (136, 7), (140, 7), (144, 8), (145, 8), (146, 8), (147, 8), (148, 8), (149, 8), (150, 8), (160, 9), (161, 10), (162, 11), (163, 10), (164, 9), (165, 10), (166, 11)]⟩
def bank764 : Array TriangleSevenLiftSeed := #[liftSeeds23[30]'(by decide), liftSeeds7[1]'(by decide), liftSeeds7[16]'(by decide), liftSeeds7[25]'(by decide), liftSeeds7[27]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds8[21]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked764 : row764.checked bank764 = true := by decide +kernel

def row765 : ShortRow := ⟨35568896791, [4], true, [7906711077912, 7906720908336, 4994226144001, 7908356687040, 8053311833348, 7924462814592], [519], [(16, 0), (17, 0), (18, 0), (19, 1), (20, 0), (21, 2), (22, 3), (80, 0), (81, 4), (82, 5), (83, 4), (84, 6), (85, 4), (86, 6), (144, 7), (145, 7), (146, 7), (147, 7), (148, 7), (149, 7), (150, 7), (272, 8), (274, 8), (336, 8), (338, 8)]⟩
def bank765 : Array TriangleSevenLiftSeed := #[liftSeeds1[29]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[16]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[7]'(by decide), liftSeeds32[30]'(by decide)]
theorem checked765 : row765.checked bank765 = true := by decide +kernel

def row766 : ShortRow := ⟨35568896919, [4], true, [7906711077912, 7906720908336, 4994226144001, 7908356687040, 7924462814592, 8053311833348], [534], [(16, 0), (17, 0), (18, 0), (19, 1), (20, 0), (21, 2), (80, 0), (81, 3), (82, 4), (83, 3), (84, 5), (85, 3), (144, 6), (145, 6), (146, 6), (147, 6), (148, 6), (149, 6), (272, 7), (274, 7), (336, 7), (338, 7)]⟩
def bank766 : Array TriangleSevenLiftSeed := #[liftSeeds1[29]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[16]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[7]'(by decide), liftSeeds32[30]'(by decide)]
theorem checked766 : row766.checked bank766 = true := by decide +kernel

def row767 : ShortRow := ⟨35568898583, [3, 4, 5, 6, 8], false, [4994226144001, 7906710340618, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906846737504, 7486451647760, 7633042572576, 7906711077912, 7924462814592], [519], [(12, 0), (17, 1), (18, 2), (19, 3), (20, 4), (21, 5), (22, 6), (33, 7), (34, 8), (35, 7), (36, 9), (37, 7), (38, 8), (40, 10), (44, 11), (65, 12), (66, 13), (67, 12), (68, 14), (69, 12), (70, 14), (72, 15), (76, 14), (80, 16), (81, 12), (82, 17), (83, 12), (84, 14), (85, 12), (86, 14), (136, 18), (140, 18), (144, 19), (145, 19), (146, 19), (147, 19), (148, 19), (149, 19), (150, 19), (160, 20), (161, 7), (162, 8), (163, 7), (164, 20), (165, 7), (166, 8), (168, 18), (172, 18), (258, 21), (264, 22), (320, 23), (322, 21), (328, 22)]⟩
def bank767 : Array TriangleSevenLiftSeed := #[liftSeeds1[16]'(by decide), liftSeeds2[14]'(by decide), liftSeeds3[2]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[20]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[20]'(by decide), liftSeeds5[2]'(by decide), liftSeeds31[29]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[20]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[7]'(by decide), liftSeeds6[16]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds8[21]'(by decide), liftSeeds9[7]'(by decide), liftSeeds33[19]'(by decide), liftSeeds27[16]'(by decide)]
theorem checked767 : row767.checked bank767 = true := by decide +kernel

def row768 : ShortRow := ⟨35568898591, [0, 1, 3, 4, 6, 8], false, [4994226144001, 7906710340618, 7906720907824, 7908356686528, 8053311832836, 7906710340105, 7906846736992, 7486451647248, 7633042572064, 7906711077400, 5854288577282, 7924462814080], [519], [(3, 0), (5, 1), (6, 2), (12, 3), (17, 4), (18, 5), (19, 6), (20, 7), (21, 8), (22, 9), (33, 10), (34, 11), (35, 10), (37, 10), (38, 11), (40, 12), (44, 13), (65, 14), (66, 15), (67, 14), (68, 16), (69, 14), (70, 16), (72, 17), (76, 16), (80, 18), (81, 14), (82, 15), (83, 14), (84, 16), (85, 14), (86, 16), (129, 19), (130, 20), (131, 21), (133, 22), (134, 23), (136, 24), (140, 24), (144, 25), (145, 25), (146, 25), (147, 25), (148, 25), (149, 25), (150, 25), (161, 10), (162, 11), (163, 10), (165, 10), (166, 11), (168, 24), (172, 24), (264, 26), (320, 27), (328, 26)]⟩
def bank768 : Array TriangleSevenLiftSeed := #[liftSeeds28[28]'(by decide), liftSeeds14[11]'(by decide), liftSeeds16[9]'(by decide), liftSeeds1[16]'(by decide), liftSeeds2[14]'(by decide), liftSeeds3[2]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[20]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds5[2]'(by decide), liftSeeds31[29]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[16]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[7]'(by decide), liftSeeds7[1]'(by decide), liftSeeds7[16]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds33[19]'(by decide), liftSeeds27[16]'(by decide)]
theorem checked768 : row768.checked bank768 = true := by decide +kernel

def row769 : ShortRow := ⟨35568898615, [7], true, [7908356687040, 7924462814592, 7906710340105, 7906720908336, 7906710340618, 7906711077912], [519], [(128, 0), (129, 1), (130, 2), (131, 3), (132, 0), (133, 4), (134, 5), (136, 6), (140, 6), (144, 7), (145, 7), (146, 7), (147, 7), (148, 7), (149, 7), (150, 7), (160, 8), (161, 9), (162, 10), (163, 9), (164, 8), (165, 9), (166, 10), (168, 6), (172, 6)]⟩
def bank769 : Array TriangleSevenLiftSeed := #[liftSeeds23[31]'(by decide), liftSeeds7[1]'(by decide), liftSeeds7[16]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds8[21]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked769 : row769.checked bank769 = true := by decide +kernel

def row770 : ShortRow := ⟨35568902679, [0, 1, 4, 6, 8], false, [4994226144001, 7906708374546, 7906846737504, 7906710340105, 7924462814592, 7906710340618, 7906711077912, 7908356687040, 8053311833348, 7906708374033, 7906720908336, 7633042572576, 7906844771408, 7633040606480], [519], [(3, 0), (5, 1), (6, 2), (20, 3), (33, 4), (34, 5), (35, 4), (37, 4), (38, 5), (65, 6), (66, 7), (67, 6), (68, 8), (69, 6), (70, 8), (72, 9), (76, 8), (129, 10), (130, 11), (131, 12), (133, 13), (134, 14), (144, 15), (148, 15), (161, 4), (162, 5), (163, 4), (165, 4), (166, 5), (258, 16), (264, 17), (320, 18), (322, 16), (328, 17)]⟩
def bank770 : Array TriangleSevenLiftSeed := #[liftSeeds12[7]'(by decide), liftSeeds14[13]'(by decide), liftSeeds16[10]'(by decide), liftSeeds3[20]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[21]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds7[1]'(by decide), liftSeeds7[16]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds0[7]'(by decide), liftSeeds32[28]'(by decide), liftSeeds33[19]'(by decide), liftSeeds9[29]'(by decide)]
theorem checked770 : row770.checked bank770 = true := by decide +kernel

def row771 : ShortRow := ⟨35568902687, [0], true, [4994226144001, 7906708374033, 7906710340105, 7906846736992, 7908356686528], [519], [(1, 0), (3, 0), (5, 1), (33, 2), (35, 2), (37, 2), (65, 3), (67, 3), (69, 3), (129, 4), (131, 5), (133, 6), (161, 2), (163, 2), (165, 2)]⟩
def bank771 : Array TriangleSevenLiftSeed := #[liftSeeds10[6]'(by decide), liftSeeds14[11]'(by decide), liftSeeds0[1]'(by decide), liftSeeds0[3]'(by decide), liftSeeds7[1]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide)]
theorem checked771 : row771.checked bank771 = true := by decide +kernel

def row772 : ShortRow := ⟨35568902711, [1], true, [7193249400066, 7906708374546, 7906710340618, 7906846737504, 7908356687040], [519], [(2, 0), (3, 0), (6, 0), (34, 1), (35, 2), (38, 1), (66, 3), (67, 4), (70, 5), (130, 6), (131, 7), (134, 8), (162, 1), (163, 2), (166, 1)]⟩
def bank772 : Array TriangleSevenLiftSeed := #[liftSeeds11[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds0[1]'(by decide), liftSeeds5[17]'(by decide), liftSeeds0[3]'(by decide), liftSeeds23[8]'(by decide), liftSeeds7[16]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[7]'(by decide)]
theorem checked772 : row772.checked bank772 = true := by decide +kernel

def row773 : ShortRow := ⟨35568960015, [1, 3, 5, 7, 8], false, [5434019316512, 7906710340105, 7908356686528, 5854288577282, 7906720907824, 7906710340618, 8053311832836, 7906846736992, 7906711077400, 7908254082184, 7924462814080], [519, 582], [(3, 0), (6, 1), (12, 2), (18, 3), (19, 3), (22, 3), (33, 4), (34, 5), (35, 4), (36, 6), (37, 4), (38, 5), (40, 7), (44, 7), (66, 8), (67, 8), (72, 9), (76, 10), (82, 8), (83, 8), (129, 11), (130, 12), (131, 11), (132, 13), (133, 11), (134, 13), (144, 14), (145, 14), (146, 14), (147, 14), (148, 14), (149, 14), (150, 14), (160, 15), (161, 4), (162, 5), (163, 4), (164, 15), (165, 4), (166, 5), (257, 16), (264, 17), (272, 18), (273, 18), (320, 19), (321, 20), (328, 9), (336, 18), (337, 18)]⟩
def bank773 : Array TriangleSevenLiftSeed := #[liftSeeds12[8]'(by decide), liftSeeds16[8]'(by decide), liftSeeds1[17]'(by decide), liftSeeds3[1]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds4[18]'(by decide), liftSeeds5[1]'(by decide), liftSeeds5[16]'(by decide), liftSeeds6[0]'(by decide), liftSeeds23[9]'(by decide), liftSeeds24[16]'(by decide), liftSeeds24[28]'(by decide), liftSeeds24[31]'(by decide), liftSeeds8[11]'(by decide), liftSeeds8[19]'(by decide), liftSeeds9[3]'(by decide), liftSeeds9[18]'(by decide), liftSeeds33[1]'(by decide), liftSeeds9[30]'(by decide), liftSeeds33[4]'(by decide)]
theorem checked773 : row773.checked bank773 = true := by decide +kernel

def row774 : ShortRow := ⟨35568960023, [3, 4, 5, 7, 8], false, [4994226144001, 7906710340618, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906846737504, 7906711077912, 7924462814592, 7908254082184, 7633042572576], [519, 582], [(12, 0), (17, 1), (18, 2), (19, 3), (20, 4), (21, 5), (22, 6), (33, 7), (34, 8), (35, 7), (36, 9), (37, 7), (38, 8), (40, 10), (44, 9), (72, 11), (76, 12), (80, 13), (81, 14), (82, 15), (83, 14), (84, 12), (85, 14), (129, 16), (130, 17), (131, 18), (132, 19), (133, 20), (134, 21), (144, 22), (145, 22), (146, 22), (147, 22), (148, 22), (149, 22), (150, 22), (160, 23), (161, 7), (162, 8), (163, 7), (164, 9), (165, 7), (166, 8), (258, 24), (264, 25), (272, 26), (274, 26), (320, 27), (322, 24), (328, 25), (336, 26), (338, 26)]⟩
def bank774 : Array TriangleSevenLiftSeed := #[liftSeeds1[18]'(by decide), liftSeeds2[17]'(by decide), liftSeeds3[2]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[20]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[2]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide), liftSeeds6[9]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[16]'(by decide), liftSeeds7[1]'(by decide), liftSeeds7[16]'(by decide), liftSeeds7[25]'(by decide), liftSeeds7[29]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds0[7]'(by decide), liftSeeds8[21]'(by decide), liftSeeds9[8]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds27[17]'(by decide)]
theorem checked774 : row774.checked bank774 = true := by decide +kernel

def row775 : ShortRow := ⟨35568960031, [0, 3, 5, 7, 8], false, [4994226144001, 7906710340618, 7906720907824, 7908356686528, 8053311832836, 7906710340105, 7906846736992, 7906711077400, 5854288577282, 7908254082184, 5434019316512, 7924462814080], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (19, 4), (21, 5), (33, 6), (34, 7), (35, 6), (36, 8), (37, 6), (38, 7), (40, 9), (44, 8), (65, 10), (67, 10), (69, 10), (72, 11), (76, 12), (81, 10), (83, 10), (85, 10), (129, 13), (130, 14), (131, 15), (132, 16), (133, 17), (134, 18), (144, 19), (145, 19), (146, 19), (147, 19), (148, 19), (149, 19), (150, 19), (160, 20), (161, 6), (162, 7), (163, 6), (164, 8), (165, 6), (166, 7), (264, 21), (272, 22), (320, 23), (328, 21), (336, 22)]⟩
def bank775 : Array TriangleSevenLiftSeed := #[liftSeeds12[8]'(by decide), liftSeeds14[11]'(by decide), liftSeeds1[18]'(by decide), liftSeeds2[17]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[2]'(by decide), liftSeeds0[3]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide), liftSeeds7[1]'(by decide), liftSeeds7[16]'(by decide), liftSeeds7[25]'(by decide), liftSeeds7[29]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds0[7]'(by decide), liftSeeds8[21]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds9[30]'(by decide)]
theorem checked775 : row775.checked bank775 = true := by decide +kernel

def row776 : ShortRow := ⟨36189520431, [8], true, [5723797881616, 5724936241984, 5725439558528, 5854288577282, 7193249399553, 8053311832836], [], [(256, 0), (264, 1), (288, 2), (296, 2)]⟩
def bank776 : Array TriangleSevenLiftSeed := #[liftSeeds26[12]'(by decide), liftSeeds33[20]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked776 : row776.checked bank776 = true := by decide +kernel

def row777 : ShortRow := ⟨36189520439, [8], true, [4994226144001, 7193249400066, 7922821137680, 7923959498048, 7924462814592, 8053311833348], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank777 : Array TriangleSevenLiftSeed := #[liftSeeds26[12]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked777 : row777.checked bank777 = true := by decide +kernel

def row778 : ShortRow := ⟨36189521423, [3], true, [5707687084553, 5707687821848, 5707819303496, 7906710340618, 8008720524300, 5725439558528], [], [(8, 0), (40, 0), (136, 1), (168, 1), (264, 0), (296, 2)]⟩
def bank778 : Array TriangleSevenLiftSeed := #[liftSeeds17[14]'(by decide), liftSeeds32[17]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked778 : row778.checked bank778 = true := by decide +kernel

def row779 : ShortRow := ⟨36189521447, [3], true, [5707687084553, 5707819303496, 7235626411032, 7906710340618, 8008720524300, 7193249523072], [], [(8, 0), (40, 1), (136, 2), (168, 3), (264, 4), (296, 1)]⟩
def bank779 : Array TriangleSevenLiftSeed := #[liftSeeds17[15]'(by decide), liftSeeds5[7]'(by decide), liftSeeds32[16]'(by decide), liftSeeds25[11]'(by decide), liftSeeds33[20]'(by decide)]
theorem checked779 : row779.checked bank779 = true := by decide +kernel

def row780 : ShortRow := ⟨36189521455, [8], true, [5723797881616, 5724936241984, 5725439558528, 5854288577282, 7193249399553, 8053311832836], [], [(256, 0), (264, 1), (288, 2), (296, 2)]⟩
def bank780 : Array TriangleSevenLiftSeed := #[liftSeeds26[12]'(by decide), liftSeeds33[20]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked780 : row780.checked bank780 = true := by decide +kernel

def row781 : ShortRow := ⟨36189521463, [8], true, [4994226144001, 5723732755216, 5724932064064, 7193249400066, 7924462814592, 8053311833348], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank781 : Array TriangleSevenLiftSeed := #[liftSeeds25[27]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked781 : row781.checked bank781 = true := by decide +kernel

def row782 : ShortRow := ⟨36189524495, [3], true, [5707687084553, 5707687821848, 7467151991880, 7906710340618, 8008720524300, 5725439558528], [], [(8, 0), (40, 1), (136, 2), (168, 2), (264, 3), (296, 4)]⟩
def bank782 : Array TriangleSevenLiftSeed := #[liftSeeds17[16]'(by decide), liftSeeds22[13]'(by decide), liftSeeds32[17]'(by decide), liftSeeds26[9]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked782 : row782.checked bank782 = true := by decide +kernel

def row783 : ShortRow := ⟨36189524503, [3], true, [5707687084553, 7467151991880, 7906710340618, 7906711077912, 8008720524300, 7924462814592], [], [(8, 0), (40, 1), (136, 2), (168, 2), (264, 3), (296, 3)]⟩
def bank783 : Array TriangleSevenLiftSeed := #[liftSeeds17[17]'(by decide), liftSeeds22[14]'(by decide), liftSeeds32[13]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked783 : row783.checked bank783 = true := by decide +kernel

def row784 : ShortRow := ⟨36189524511, [8], true, [4994226144001, 5724936241984, 5725439558528, 5854288577282, 7486451647248, 8053311832836], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank784 : Array TriangleSevenLiftSeed := #[liftSeeds26[9]'(by decide), liftSeeds33[19]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked784 : row784.checked bank784 = true := by decide +kernel

def row785 : ShortRow := ⟨36189524519, [3], true, [5707687084553, 7235626411032, 7467151991880, 7906710340618, 8008720524300, 7193249523072], [], [(8, 0), (40, 1), (136, 2), (168, 3), (264, 4), (296, 1)]⟩
def bank785 : Array TriangleSevenLiftSeed := #[liftSeeds17[18]'(by decide), liftSeeds5[7]'(by decide), liftSeeds32[16]'(by decide), liftSeeds25[11]'(by decide), liftSeeds33[20]'(by decide)]
theorem checked785 : row785.checked bank785 = true := by decide +kernel

def row786 : ShortRow := ⟨36189524527, [8], true, [5724936241984, 5725439558528, 5854288577282, 7193249399553, 7486451647248, 8053311832836], [], [(256, 0), (264, 1), (288, 2), (296, 2)]⟩
def bank786 : Array TriangleSevenLiftSeed := #[liftSeeds26[9]'(by decide), liftSeeds33[20]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked786 : row786.checked bank786 = true := by decide +kernel

def row787 : ShortRow := ⟨36189524535, [8], true, [4994226144001, 7193249400066, 7486451647760, 7923959498048, 7924462814592, 8053311833348], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank787 : Array TriangleSevenLiftSeed := #[liftSeeds26[12]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked787 : row787.checked bank787 = true := by decide +kernel

def row788 : ShortRow := ⟨36189525519, [3], true, [5707687084553, 5707687821848, 5707819303496, 7906710340618, 8008720524300, 5725439558528], [], [(8, 0), (40, 1), (136, 2), (168, 2), (264, 3), (296, 4)]⟩
def bank788 : Array TriangleSevenLiftSeed := #[liftSeeds17[14]'(by decide), liftSeeds22[13]'(by decide), liftSeeds32[17]'(by decide), liftSeeds26[9]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked788 : row788.checked bank788 = true := by decide +kernel

def row789 : ShortRow := ⟨36189525527, [3], true, [5707687084553, 5707819303496, 7906710340618, 7906711077912, 8008720524300, 7924462814592], [], [(8, 0), (40, 1), (136, 2), (168, 2), (264, 3), (296, 3)]⟩
def bank789 : Array TriangleSevenLiftSeed := #[liftSeeds17[17]'(by decide), liftSeeds22[14]'(by decide), liftSeeds32[13]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked789 : row789.checked bank789 = true := by decide +kernel

def row790 : ShortRow := ⟨36189525535, [8], true, [4994226144001, 5724936241984, 5725439558528, 5854288577282, 7486451647248, 8053311832836], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank790 : Array TriangleSevenLiftSeed := #[liftSeeds26[9]'(by decide), liftSeeds33[19]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked790 : row790.checked bank790 = true := by decide +kernel

def row791 : ShortRow := ⟨36189525543, [3], true, [5707687084553, 5707819303496, 7235626411032, 7906710340618, 8008720524300, 7193249523072], [], [(8, 0), (40, 1), (136, 2), (168, 3), (264, 4), (296, 1)]⟩
def bank791 : Array TriangleSevenLiftSeed := #[liftSeeds17[18]'(by decide), liftSeeds5[7]'(by decide), liftSeeds32[16]'(by decide), liftSeeds25[11]'(by decide), liftSeeds33[20]'(by decide)]
theorem checked791 : row791.checked bank791 = true := by decide +kernel

def row792 : ShortRow := ⟨36189525551, [8], true, [5724936241984, 5725439558528, 5854288577282, 7193249399553, 7486451647248, 8053311832836], [], [(256, 0), (264, 1), (288, 2), (296, 2)]⟩
def bank792 : Array TriangleSevenLiftSeed := #[liftSeeds26[9]'(by decide), liftSeeds33[20]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked792 : row792.checked bank792 = true := by decide +kernel

def row793 : ShortRow := ⟨36189525559, [8], true, [4994226144001, 5723732755216, 5724932064064, 7193249400066, 7924462814592, 8053311833348], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank793 : Array TriangleSevenLiftSeed := #[liftSeeds25[27]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked793 : row793.checked bank793 = true := by decide +kernel

def row794 : ShortRow := ⟨36189526543, [3], true, [5707687084553, 5707687821848, 7906710340618, 7906842559560, 8008720524300, 5725439558528], [], [(8, 0), (40, 1), (136, 2), (168, 2), (264, 3), (296, 4)]⟩
def bank794 : Array TriangleSevenLiftSeed := #[liftSeeds17[16]'(by decide), liftSeeds21[31]'(by decide), liftSeeds32[17]'(by decide), liftSeeds9[0]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked794 : row794.checked bank794 = true := by decide +kernel

def row795 : ShortRow := ⟨36189526567, [3], true, [5707687084553, 7235626411032, 7906710340618, 7906842559560, 8008720524300, 7193249523072], [], [(8, 0), (40, 1), (136, 2), (168, 3), (264, 4), (296, 1)]⟩
def bank795 : Array TriangleSevenLiftSeed := #[liftSeeds17[18]'(by decide), liftSeeds5[7]'(by decide), liftSeeds32[16]'(by decide), liftSeeds25[11]'(by decide), liftSeeds33[20]'(by decide)]
theorem checked795 : row795.checked bank795 = true := by decide +kernel

def row796 : ShortRow := ⟨36189526575, [8], true, [5287428391696, 5724936241984, 5725439558528, 5854288577282, 7193249399553, 8053311832836], [], [(256, 0), (264, 1), (288, 2), (296, 2)]⟩
def bank796 : Array TriangleSevenLiftSeed := #[liftSeeds9[0]'(by decide), liftSeeds33[20]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked796 : row796.checked bank796 = true := by decide +kernel

def row797 : ShortRow := ⟨36189526583, [8], true, [4994226144001, 7193249400066, 7486451647760, 7923959498048, 7924462814592, 8053311833348], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank797 : Array TriangleSevenLiftSeed := #[liftSeeds8[31]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked797 : row797.checked bank797 = true := by decide +kernel

def row798 : ShortRow := ⟨36206297615, [1], true, [5854288577282, 7906710340618, 5707194335824, 5707697652272, 5707823481440, 5709333430976], [519], [(2, 0), (3, 1), (6, 2), (18, 3), (19, 3), (22, 3), (34, 4), (35, 5), (38, 4), (66, 6), (67, 6), (70, 6), (130, 7), (131, 7), (134, 8), (146, 3), (147, 3), (150, 3), (162, 4), (163, 5), (166, 4)]⟩
def bank798 : Array TriangleSevenLiftSeed := #[liftSeeds11[10]'(by decide), liftSeeds13[9]'(by decide), liftSeeds16[21]'(by decide), liftSeeds3[8]'(by decide), liftSeeds4[13]'(by decide), liftSeeds21[27]'(by decide), liftSeeds5[16]'(by decide), liftSeeds7[20]'(by decide), liftSeeds8[2]'(by decide)]
theorem checked798 : row798.checked bank798 = true := by decide +kernel

def row799 : ShortRow := ⟨36206297639, [5], true, [7193347826784, 7194319070496, 7195361092656, 5707687084553, 7906710340618, 8008720524300], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 3), (38, 3), (40, 4), (160, 5), (161, 5), (162, 5), (163, 5), (164, 5), (165, 5), (166, 5), (168, 5)]⟩
def bank799 : Array TriangleSevenLiftSeed := #[liftSeeds21[4]'(by decide), liftSeeds4[12]'(by decide), liftSeeds4[14]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked799 : row799.checked bank799 = true := by decide +kernel

def row800 : ShortRow := ⟨36206297647, [5], true, [5707697652272, 5707823481440, 5724370010912, 5707687084553, 7906710340618, 8008720524300], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 5), (163, 1), (164, 5), (165, 1), (166, 5), (168, 5)]⟩
def bank800 : Array TriangleSevenLiftSeed := #[liftSeeds21[4]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked800 : row800.checked bank800 = true := by decide +kernel

def row801 : ShortRow := ⟨36206297655, [5], true, [7906720908336, 7906846737504, 7923393266976, 5707687084553, 7906710340618, 8008720524300], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (160, 5), (161, 1), (162, 2), (163, 1), (164, 5), (165, 1), (166, 2), (168, 5)]⟩
def bank801 : Array TriangleSevenLiftSeed := #[liftSeeds21[4]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked801 : row801.checked bank801 = true := by decide +kernel

def row802 : ShortRow := ⟨36223074863, [8], true, [5723797881616, 5724370010912, 5724936241984, 5725439558528, 5854288577282, 7193249399553, 8053311832836], [], [(256, 0), (264, 1)]⟩
def bank802 : Array TriangleSevenLiftSeed := #[liftSeeds26[12]'(by decide), liftSeeds33[20]'(by decide)]
theorem checked802 : row802.checked bank802 = true := by decide +kernel

def row803 : ShortRow := ⟨36223074871, [8], true, [4994226144001, 7193249400066, 7922821137680, 7923393266976, 7923959498048, 7924462814592, 8053311833348], [], [(256, 0), (264, 1)]⟩
def bank803 : Array TriangleSevenLiftSeed := #[liftSeeds26[12]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked803 : row803.checked bank803 = true := by decide +kernel

def row804 : ShortRow := ⟨37716247071, [4, 5, 6, 7, 8], false, [4994226144001, 5818859815442, 7906846736992, 7871281578625, 7924462814080, 7906711077400, 7906710340618, 8017883070996, 8053311832836, 7908356686528, 7871281579138, 7906710340105, 7906720907824, 5854288577282, 5029654905361], [519], [(33, 0), (34, 1), (35, 0), (36, 2), (37, 0), (38, 1), (40, 3), (44, 4), (65, 5), (66, 6), (67, 5), (68, 7), (69, 5), (70, 7), (72, 8), (76, 7), (80, 9), (132, 10), (136, 11), (140, 11), (144, 12), (160, 13), (164, 2), (168, 11), (172, 11), (264, 14), (272, 15), (288, 16), (296, 14), (320, 17), (328, 14), (336, 15)]⟩
def bank804 : Array TriangleSevenLiftSeed := #[liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds31[27]'(by decide), liftSeeds22[20]'(by decide), liftSeeds31[29]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[16]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[23]'(by decide), liftSeeds32[11]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds25[19]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds9[22]'(by decide), liftSeeds28[8]'(by decide)]
theorem checked804 : row804.checked bank804 = true := by decide +kernel

def row805 : ShortRow := ⟨37716247319, [4, 5, 6, 7, 8], false, [4994226144001, 7323740095522, 7906711077912, 7908356687040, 8017883071508, 7339850892552, 7323740095009, 7871281579138, 7906846737504, 8053311833348, 7906710340105, 5029654905361, 7906720908336, 7924462814592, 7871281578625, 7906710340618], [519], [(18, 0), (36, 1), (40, 2), (44, 3), (65, 4), (66, 5), (67, 4), (68, 6), (69, 4), (70, 6), (72, 7), (76, 6), (80, 8), (82, 9), (132, 10), (136, 11), (140, 11), (144, 12), (160, 13), (164, 13), (168, 11), (172, 11), (258, 14), (272, 15), (274, 15), (288, 16), (320, 17), (322, 17), (336, 15), (338, 15)]⟩
def bank805 : Array TriangleSevenLiftSeed := #[liftSeeds3[10]'(by decide), liftSeeds31[27]'(by decide), liftSeeds4[31]'(by decide), liftSeeds31[29]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[27]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[4]'(by decide), liftSeeds6[16]'(by decide), liftSeeds32[11]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds8[15]'(by decide), liftSeeds9[5]'(by decide), liftSeeds32[30]'(by decide), liftSeeds0[10]'(by decide), liftSeeds9[26]'(by decide)]
theorem checked805 : row805.checked bank805 = true := by decide +kernel

def row806 : ShortRow := ⟨37716247327, [4, 5, 6, 7, 8], false, [4994226144001, 5818859815442, 7906846736992, 7339850892040, 7871281578625, 8017883070996, 7871281579138, 7906710340105, 7908356686528, 7323740095522, 7906720907824, 8053311832836, 7906711077400, 7924462814080, 5029654905361, 5854288577282, 7323740095009, 7906710340618], [519], [(36, 0), (40, 1), (44, 2), (65, 3), (66, 4), (67, 3), (68, 5), (69, 3), (70, 5), (72, 6), (76, 5), (80, 7), (132, 8), (136, 9), (140, 9), (144, 10), (160, 11), (164, 11), (168, 9), (172, 9), (272, 12), (288, 13), (320, 14), (336, 12)]⟩
def bank806 : Array TriangleSevenLiftSeed := #[liftSeeds31[27]'(by decide), liftSeeds22[20]'(by decide), liftSeeds31[29]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[16]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[4]'(by decide), liftSeeds32[11]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds8[15]'(by decide), liftSeeds32[30]'(by decide), liftSeeds9[22]'(by decide), liftSeeds9[26]'(by decide)]
theorem checked806 : row806.checked bank806 = true := by decide +kernel

def row807 : ShortRow := ⟨37720441367, [3, 4, 5, 6, 7], false, [5029654905361, 7871281579138, 7906846737504, 7922248516872, 8017883071508, 5577196388929, 7906710340618, 7924462814592, 7871281578625, 7906720908336, 8034987476036, 5561086329601, 7906710340105, 7906711077912, 7908356687040, 8053311833348], [519], [(12, 0), (18, 1), (33, 2), (34, 3), (35, 2), (36, 4), (37, 2), (38, 3), (40, 5), (44, 6), (66, 7), (72, 8), (80, 9), (82, 10), (132, 11), (136, 12), (140, 12), (144, 13), (160, 14), (164, 4), (168, 12), (172, 12), (272, 15), (274, 15), (288, 16), (290, 3), (320, 17), (322, 17), (336, 15), (338, 15)]⟩
def bank807 : Array TriangleSevenLiftSeed := #[liftSeeds1[22]'(by decide), liftSeeds3[10]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds31[27]'(by decide), liftSeeds5[3]'(by decide), liftSeeds31[29]'(by decide), liftSeeds5[27]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[10]'(by decide), liftSeeds6[16]'(by decide), liftSeeds32[11]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds8[23]'(by decide), liftSeeds32[30]'(by decide), liftSeeds0[10]'(by decide), liftSeeds33[3]'(by decide)]
theorem checked807 : row807.checked bank807 = true := by decide +kernel

def row808 : ShortRow := ⟨38253117967, [3, 4, 5, 6, 7], false, [5672258323073, 5707687821848, 5707823481440, 5854288577282, 8008720524300, 8017883070996, 5709333430976, 5707687084553, 5707697652272, 5725439558528, 7871281579138, 5818859815442, 8053311832836, 7906710340618, 8044149286020], [519], [(17, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (65, 5), (66, 6), (67, 6), (68, 7), (69, 7), (70, 6), (72, 8), (80, 9), (81, 10), (136, 11), (144, 12), (160, 13), (168, 11), (264, 14), (272, 15), (273, 15), (288, 16), (289, 1), (296, 16), (320, 17), (321, 18), (328, 8), (336, 15), (337, 15)]⟩
def bank808 : Array TriangleSevenLiftSeed := #[liftSeeds31[12]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds4[26]'(by decide), liftSeeds22[20]'(by decide), liftSeeds32[0]'(by decide), liftSeeds5[16]'(by decide), liftSeeds23[9]'(by decide), liftSeeds6[0]'(by decide), liftSeeds23[23]'(by decide), liftSeeds23[27]'(by decide), liftSeeds32[17]'(by decide), liftSeeds8[11]'(by decide), liftSeeds25[19]'(by decide), liftSeeds9[18]'(by decide), liftSeeds33[1]'(by decide), liftSeeds9[22]'(by decide), liftSeeds28[8]'(by decide), liftSeeds33[4]'(by decide)]
theorem checked808 : row808.checked bank808 = true := by decide +kernel

def row809 : ShortRow := ⟨38255215119, [3, 4, 5, 6, 7], false, [5672258323073, 5707687821848, 5707823481440, 5854288577282, 8008720524300, 8017883070996, 5709333430976, 5707687084553, 5707697652272, 5725439558528, 5835964219970, 7871281579138, 8034987475524, 5723225260808, 5818859815442, 7906710340618, 8044149286020, 8053311832836], [519], [(17, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (65, 5), (72, 6), (80, 7), (81, 8), (136, 9), (144, 10), (160, 11), (168, 9), (272, 12), (273, 12), (288, 13), (289, 1), (320, 14), (321, 15), (336, 12), (337, 12)]⟩
def bank809 : Array TriangleSevenLiftSeed := #[liftSeeds31[12]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds4[26]'(by decide), liftSeeds22[17]'(by decide), liftSeeds32[0]'(by decide), liftSeeds6[0]'(by decide), liftSeeds23[23]'(by decide), liftSeeds23[27]'(by decide), liftSeeds32[17]'(by decide), liftSeeds8[11]'(by decide), liftSeeds25[19]'(by decide), liftSeeds33[1]'(by decide), liftSeeds9[22]'(by decide), liftSeeds28[8]'(by decide), liftSeeds33[4]'(by decide)]
theorem checked809 : row809.checked bank809 = true := by decide +kernel

def row810 : ShortRow := ⟨39863730743, [3, 5, 6, 7, 8], false, [4994226144001, 7194891076642, 7880444249224, 7906711077912, 7908356687040, 8027045004324, 7193249400066, 7906710340105, 7906720908336, 8053311833348, 7906846737504, 7906710340618, 7924462814592, 4995867820577], [519], [(12, 0), (40, 1), (65, 2), (66, 3), (67, 2), (68, 4), (69, 2), (70, 4), (72, 5), (76, 4), (80, 6), (81, 2), (82, 7), (83, 2), (84, 4), (85, 2), (86, 4), (129, 8), (130, 9), (131, 10), (132, 11), (133, 12), (134, 13), (144, 14), (145, 14), (146, 14), (147, 14), (148, 14), (149, 14), (150, 14), (160, 15), (264, 16), (272, 17), (288, 18), (296, 16), (320, 19), (328, 16), (336, 17)]⟩
def bank810 : Array TriangleSevenLiftSeed := #[liftSeeds1[27]'(by decide), liftSeeds5[9]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[17]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[2]'(by decide), liftSeeds6[16]'(by decide), liftSeeds6[26]'(by decide), liftSeeds7[11]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[4]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds0[7]'(by decide), liftSeeds8[13]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds0[10]'(by decide), liftSeeds9[24]'(by decide)]
theorem checked810 : row810.checked bank810 = true := by decide +kernel

def row811 : ShortRow := ⟨39863730839, [0, 3, 5, 6, 8], false, [4994226144001, 7880444249224, 7906720908336, 7906710340618, 7908356687040, 8027045004324, 8053311833348, 7906710340105, 7906846737504, 7906711077912, 7924462814592, 4995867820577, 7906720785448], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (19, 4), (21, 5), (34, 6), (65, 7), (66, 8), (67, 7), (68, 9), (69, 7), (70, 9), (72, 10), (76, 9), (80, 11), (81, 7), (82, 12), (83, 7), (84, 9), (85, 7), (86, 9), (129, 13), (131, 14), (133, 15), (145, 16), (147, 16), (149, 16), (160, 17), (162, 6), (258, 18), (264, 19), (272, 20), (274, 20), (288, 21), (290, 6), (320, 22), (322, 22), (328, 19), (336, 20), (338, 20)]⟩
def bank811 : Array TriangleSevenLiftSeed := #[liftSeeds13[11]'(by decide), liftSeeds15[18]'(by decide), liftSeeds1[13]'(by decide), liftSeeds2[26]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds21[28]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[18]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[3]'(by decide), liftSeeds6[16]'(by decide), liftSeeds6[27]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide), liftSeeds8[14]'(by decide), liftSeeds9[4]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds0[10]'(by decide), liftSeeds9[25]'(by decide)]
theorem checked811 : row811.checked bank811 = true := by decide +kernel

def row812 : ShortRow := ⟨39863732751, [5], true, [5828021748258, 7906720907824, 7906846736992, 8027045003812, 7880444248712, 7906710340105, 7924462814080], [], [(32, 0), (33, 1), (40, 2), (160, 0), (161, 1), (288, 3), (289, 1), (296, 3)]⟩
def bank812 : Array TriangleSevenLiftSeed := #[liftSeeds4[6]'(by decide), liftSeeds21[27]'(by decide), liftSeeds21[31]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked812 : row812.checked bank812 = true := by decide +kernel

def row813 : ShortRow := ⟨39863732759, [2], true, [8008823129100, 8027045004324, 8053311833348, 7908356687040], [519], [(4, 0), (5, 0), (6, 0), (20, 1), (21, 2), (22, 3), (68, 4), (69, 5), (70, 4), (84, 4), (85, 5), (86, 4), (132, 6), (133, 7), (134, 8), (148, 9), (149, 9), (150, 9)]⟩
def bank813 : Array TriangleSevenLiftSeed := #[liftSeeds1[4]'(by decide), liftSeeds3[16]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[3]'(by decide), liftSeeds7[27]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked813 : row813.checked bank813 = true := by decide +kernel

def row814 : ShortRow := ⟨39863732767, [5], true, [4995867820577, 5828021748258, 7906720907824, 7906846736992, 8027045003812, 7880444248712, 7924462814080], [], [(32, 0), (40, 1), (160, 2), (288, 3), (296, 4)]⟩
def bank814 : Array TriangleSevenLiftSeed := #[liftSeeds4[6]'(by decide), liftSeeds5[9]'(by decide), liftSeeds25[10]'(by decide), liftSeeds9[22]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked814 : row814.checked bank814 = true := by decide +kernel

def row815 : ShortRow := ⟨39863732783, [5], true, [5828021748258, 7194891076129, 7906720907824, 7906846736992, 8027045003812, 7880444248712, 7924462814080], [], [(32, 0), (40, 1), (160, 0), (288, 2), (296, 2)]⟩
def bank815 : Array TriangleSevenLiftSeed := #[liftSeeds4[6]'(by decide), liftSeeds21[31]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked815 : row815.checked bank815 = true := by decide +kernel

def row816 : ShortRow := ⟨39863732791, [5], true, [4995867820577, 7194891076642, 7906720908336, 7906846737504, 8027045004324, 7880444249224, 7924462814592], [], [(32, 0), (40, 1), (160, 2), (288, 3), (296, 4)]⟩
def bank816 : Array TriangleSevenLiftSeed := #[liftSeeds21[5]'(by decide), liftSeeds5[9]'(by decide), liftSeeds25[10]'(by decide), liftSeeds0[10]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked816 : row816.checked bank816 = true := by decide +kernel

def row817 : ShortRow := ⟨39863732887, [0], true, [4994226144001, 4995867820577, 7906710340105, 7908356687040], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 4), (21, 5), (65, 6), (67, 6), (69, 6), (81, 6), (83, 6), (85, 6), (129, 7), (131, 8), (133, 9), (145, 10), (147, 10), (149, 10)]⟩
def bank817 : Array TriangleSevenLiftSeed := #[liftSeeds10[22]'(by decide), liftSeeds11[27]'(by decide), liftSeeds13[30]'(by decide), liftSeeds2[13]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[29]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked817 : row817.checked bank817 = true := by decide +kernel

def row818 : ShortRow := ⟨39863733783, [5], true, [4995867820577, 4995868312160, 7906720908336, 8027045004324, 4995937125248, 5809799873034, 7879470793352], [], [(32, 0), (34, 1), (40, 2), (160, 3), (162, 1), (288, 4), (290, 1), (296, 5)]⟩
def bank818 : Array TriangleSevenLiftSeed := #[liftSeeds21[6]'(by decide), liftSeeds21[28]'(by decide), liftSeeds5[9]'(by decide), liftSeeds25[10]'(by decide), liftSeeds0[10]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked818 : row818.checked bank818 = true := by decide +kernel

def row819 : ShortRow := ⟨39863733791, [5], true, [4995867820577, 5828021748258, 7906720907824, 7906846736992, 8027045003812, 7880444248712, 7924462814080], [], [(32, 0), (40, 1), (160, 2), (288, 3), (296, 4)]⟩
def bank819 : Array TriangleSevenLiftSeed := #[liftSeeds4[6]'(by decide), liftSeeds5[9]'(by decide), liftSeeds25[10]'(by decide), liftSeeds9[22]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked819 : row819.checked bank819 = true := by decide +kernel

def row820 : ShortRow := ⟨39863733815, [5], true, [4995867820577, 4995868312160, 7194891076642, 7906720908336, 8027045004324, 4995937125248, 7879470793352], [], [(32, 0), (40, 1), (160, 2), (288, 3), (296, 4)]⟩
def bank820 : Array TriangleSevenLiftSeed := #[liftSeeds21[5]'(by decide), liftSeeds5[9]'(by decide), liftSeeds25[10]'(by decide), liftSeeds0[10]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked820 : row820.checked bank820 = true := by decide +kernel

def row821 : ShortRow := ⟨39863734815, [0], true, [4994226144001, 4995867820577, 7906710340105, 7908356686528], [519], [(1, 0), (3, 0), (5, 0), (17, 1), (19, 2), (21, 3), (65, 4), (67, 4), (69, 4), (81, 4), (83, 4), (85, 4), (129, 5), (131, 6), (133, 7), (145, 8), (147, 8), (149, 8)]⟩
def bank821 : Array TriangleSevenLiftSeed := #[liftSeeds10[23]'(by decide), liftSeeds2[14]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[30]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked821 : row821.checked bank821 = true := by decide +kernel

def row822 : ShortRow := ⟨39863734839, [5], true, [4995867820577, 7194891076642, 7906720908336, 7906846737504, 8027045004324, 7880444249224, 7924462814592], [], [(32, 0), (40, 1), (160, 2), (288, 3), (296, 4)]⟩
def bank822 : Array TriangleSevenLiftSeed := #[liftSeeds21[7]'(by decide), liftSeeds5[9]'(by decide), liftSeeds8[13]'(by decide), liftSeeds0[10]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked822 : row822.checked bank822 = true := by decide +kernel

def row823 : ShortRow := ⟨39863734935, [0], true, [4994226144001, 4995867820577, 7906710340105, 7908356687040], [519], [(1, 0), (3, 0), (5, 0), (17, 1), (19, 2), (21, 3), (65, 4), (67, 4), (69, 4), (81, 4), (83, 4), (85, 4), (129, 5), (131, 6), (133, 7), (145, 8), (147, 8), (149, 8)]⟩
def bank823 : Array TriangleSevenLiftSeed := #[liftSeeds10[24]'(by decide), liftSeeds2[14]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[30]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked823 : row823.checked bank823 = true := by decide +kernel

def row824 : ShortRow := ⟨39863736847, [5], true, [5828021748258, 7906720907824, 7906846736992, 8027045003812, 7880444248712, 7906710340105, 7924462814080], [], [(32, 0), (33, 1), (40, 2), (160, 0), (161, 1), (288, 3), (289, 1), (296, 3)]⟩
def bank824 : Array TriangleSevenLiftSeed := #[liftSeeds4[6]'(by decide), liftSeeds21[27]'(by decide), liftSeeds21[31]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked824 : row824.checked bank824 = true := by decide +kernel

def row825 : ShortRow := ⟨39863736855, [5], true, [4995867820577, 7906720908336, 7906846737504, 8027045004324, 7880444249224, 7906710340618, 7924462814592], [], [(32, 0), (34, 1), (40, 2), (160, 3), (162, 1), (288, 4), (290, 1), (296, 5)]⟩
def bank825 : Array TriangleSevenLiftSeed := #[liftSeeds21[8]'(by decide), liftSeeds21[28]'(by decide), liftSeeds5[9]'(by decide), liftSeeds25[10]'(by decide), liftSeeds0[10]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked825 : row825.checked bank825 = true := by decide +kernel

def row826 : ShortRow := ⟨39863736863, [5], true, [4995867820577, 5828021748258, 7906720907824, 7906846736992, 8027045003812, 7880444248712, 7924462814080], [], [(32, 0), (40, 1), (160, 2), (288, 3), (296, 4)]⟩
def bank826 : Array TriangleSevenLiftSeed := #[liftSeeds4[6]'(by decide), liftSeeds5[9]'(by decide), liftSeeds25[10]'(by decide), liftSeeds9[22]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked826 : row826.checked bank826 = true := by decide +kernel

def row827 : ShortRow := ⟨39863736879, [5], true, [5828021748258, 7194891076129, 7906720907824, 7906846736992, 8027045003812, 7880444248712, 7924462814080], [], [(32, 0), (40, 1), (160, 0), (288, 2), (296, 2)]⟩
def bank827 : Array TriangleSevenLiftSeed := #[liftSeeds4[6]'(by decide), liftSeeds21[31]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked827 : row827.checked bank827 = true := by decide +kernel

def row828 : ShortRow := ⟨39863736887, [5], true, [4995867820577, 7194891076642, 7906720908336, 7906846737504, 8027045004324, 7880444249224, 7924462814592], [], [(32, 0), (40, 1), (160, 2), (288, 3), (296, 4)]⟩
def bank828 : Array TriangleSevenLiftSeed := #[liftSeeds21[5]'(by decide), liftSeeds5[9]'(by decide), liftSeeds25[10]'(by decide), liftSeeds0[10]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked828 : row828.checked bank828 = true := by decide +kernel

def row829 : ShortRow := ⟨39863796247, [0, 3, 5, 6, 8], false, [4994226144001, 7880444249224, 7906720908336, 7906710340618, 7908356687040, 8027045004324, 8053311833348, 7906710340105, 7906846737504, 7906711077912, 7924462814592, 4995867820577], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (19, 4), (21, 5), (34, 6), (40, 7), (65, 8), (66, 9), (67, 8), (68, 10), (69, 8), (70, 10), (72, 11), (76, 10), (80, 12), (81, 8), (82, 13), (83, 8), (84, 10), (85, 8), (86, 10), (129, 14), (131, 15), (133, 16), (145, 17), (147, 17), (149, 17), (160, 18), (162, 6), (258, 19), (264, 20), (272, 21), (274, 21), (288, 22), (290, 6), (296, 20), (320, 23), (322, 19), (328, 20), (336, 21), (338, 21)]⟩
def bank829 : Array TriangleSevenLiftSeed := #[liftSeeds13[13]'(by decide), liftSeeds15[20]'(by decide), liftSeeds1[18]'(by decide), liftSeeds2[16]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds21[28]'(by decide), liftSeeds5[9]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[28]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[24]'(by decide), liftSeeds6[16]'(by decide), liftSeeds7[0]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide), liftSeeds8[20]'(by decide), liftSeeds9[8]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds0[10]'(by decide), liftSeeds28[9]'(by decide)]
theorem checked829 : row829.checked bank829 = true := by decide +kernel

def row830 : ShortRow := ⟨39863798295, [5], true, [4995867820577, 7906720908336, 7906846737504, 8027045004324, 7880444249224, 7906710340618, 7924462814592], [], [(32, 0), (34, 1), (40, 2), (160, 3), (162, 1), (288, 4), (290, 1), (296, 5)]⟩
def bank830 : Array TriangleSevenLiftSeed := #[liftSeeds21[9]'(by decide), liftSeeds21[28]'(by decide), liftSeeds5[9]'(by decide), liftSeeds25[10]'(by decide), liftSeeds0[10]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked830 : row830.checked bank830 = true := by decide +kernel

def row831 : ShortRow := ⟨39864254999, [3], true, [7880444249224, 7906679620648, 7906710340105, 7906710340618, 7906711077912, 8053311833348], [], [(8, 0), (12, 1), (72, 2), (76, 3), (264, 4), (328, 4)]⟩
def bank831 : Array TriangleSevenLiftSeed := #[liftSeeds1[10]'(by decide), liftSeeds1[21]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked831 : row831.checked bank831 = true := by decide +kernel

def row832 : ShortRow := ⟨39864255007, [3], true, [7880444248712, 7906679620136, 7906710340105, 7906710340618, 7906711077400, 8053311832836], [], [(8, 0), (12, 1), (72, 2), (76, 3), (264, 4), (328, 4)]⟩
def bank832 : Array TriangleSevenLiftSeed := #[liftSeeds17[19]'(by decide), liftSeeds1[21]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked832 : row832.checked bank832 = true := by decide +kernel

def row833 : ShortRow := ⟨39880507927, [3], true, [7880444249224, 7906710340105, 7906710340618, 7906711077912, 7906846737504, 8053311833348, 8027045004324, 8034997797956], [], [(8, 0), (12, 0), (40, 1), (72, 2), (264, 3), (296, 3), (328, 3)]⟩
def bank833 : Array TriangleSevenLiftSeed := #[liftSeeds1[11]'(by decide), liftSeeds5[9]'(by decide), liftSeeds0[5]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked833 : row833.checked bank833 = true := by decide +kernel

def row834 : ShortRow := ⟨39880507935, [8], true, [5020492972801, 5854288577282, 7922821137168, 7924462814080, 8053311832836, 7906846736992], [], [(256, 0), (264, 1), (288, 2), (296, 1), (320, 0), (328, 1)]⟩
def bank834 : Array TriangleSevenLiftSeed := #[liftSeeds26[13]'(by decide), liftSeeds33[19]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked834 : row834.checked bank834 = true := by decide +kernel

def row835 : ShortRow := ⟨39880507959, [8], true, [5020492972801, 7219516228866, 7922821137680, 7924462814592, 8053311833348, 7906846737504], [], [(256, 0), (264, 1), (288, 2), (296, 1), (320, 3), (328, 1)]⟩
def bank835 : Array TriangleSevenLiftSeed := #[liftSeeds26[13]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide), liftSeeds9[24]'(by decide)]
theorem checked835 : row835.checked bank835 = true := by decide +kernel

def row836 : ShortRow := ⟨39880509967, [3], true, [5270746202696, 7880444248712, 7906710340105, 7906710340618, 7906711077400, 8008823129100], [], [(8, 0), (40, 0), (264, 0), (296, 1)]⟩
def bank836 : Array TriangleSevenLiftSeed := #[liftSeeds17[25]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked836 : row836.checked bank836 = true := by decide +kernel

def row837 : ShortRow := ⟨39880509975, [3], true, [7880444249224, 7906710340105, 7906710340618, 7906711077912, 7906842559560, 8008823129100], [], [(8, 0), (40, 1), (264, 2), (296, 2)]⟩
def bank837 : Array TriangleSevenLiftSeed := #[liftSeeds1[11]'(by decide), liftSeeds5[9]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked837 : row837.checked bank837 = true := by decide +kernel

def row838 : ShortRow := ⟨39880509983, [3], true, [5270746202696, 7880444248712, 7906710340105, 7906710340618, 7906711077400, 8008823129100], [], [(8, 0), (40, 0), (264, 1), (296, 1)]⟩
def bank838 : Array TriangleSevenLiftSeed := #[liftSeeds17[25]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked838 : row838.checked bank838 = true := by decide +kernel

def row839 : ShortRow := ⟨39880509999, [3], true, [5270746202696, 7880444248712, 7906710340105, 7906710340618, 7906711077400, 8008823129100], [], [(8, 0), (40, 0), (264, 0), (296, 1)]⟩
def bank839 : Array TriangleSevenLiftSeed := #[liftSeeds17[25]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked839 : row839.checked bank839 = true := by decide +kernel

def row840 : ShortRow := ⟨39880510007, [3], true, [7880444249224, 7906710340105, 7906710340618, 7906711077912, 7906842559560, 8008823129100], [], [(8, 0), (40, 1), (264, 2), (296, 2)]⟩
def bank840 : Array TriangleSevenLiftSeed := #[liftSeeds1[11]'(by decide), liftSeeds5[9]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked840 : row840.checked bank840 = true := by decide +kernel

def row841 : ShortRow := ⟨39880510999, [3], true, [5809799873034, 7879470793352, 7882490692120, 7906710340105, 7906842559048, 8008823128588], [], [(8, 0), (40, 1), (264, 2), (296, 2)]⟩
def bank841 : Array TriangleSevenLiftSeed := #[liftSeeds1[11]'(by decide), liftSeeds5[9]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked841 : row841.checked bank841 = true := by decide +kernel

def row842 : ShortRow := ⟨39880511007, [3], true, [5270746202696, 5809799873034, 7880444248712, 7906710340105, 7906711077400, 8008823128588], [], [(8, 0), (40, 0), (264, 1), (296, 1)]⟩
def bank842 : Array TriangleSevenLiftSeed := #[liftSeeds17[25]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked842 : row842.checked bank842 = true := by decide +kernel

def row843 : ShortRow := ⟨39880511031, [3], true, [5809799873034, 7879470793352, 7882490692120, 7906710340105, 7906842559048, 8008823128588], [], [(8, 0), (40, 1), (264, 2), (296, 2)]⟩
def bank843 : Array TriangleSevenLiftSeed := #[liftSeeds1[11]'(by decide), liftSeeds5[9]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked843 : row843.checked bank843 = true := by decide +kernel

def row844 : ShortRow := ⟨39880512023, [8], true, [7469836305728, 7486273962753, 7486273963266, 7486451647760, 7924462814592, 8053311833348], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank844 : Array TriangleSevenLiftSeed := #[liftSeeds26[13]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked844 : row844.checked bank844 = true := by decide +kernel

def row845 : ShortRow := ⟨39880512031, [8], true, [5854288577282, 7469836305216, 7486273962753, 7486451647248, 7924462814080, 8053311832836], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank845 : Array TriangleSevenLiftSeed := #[liftSeeds26[13]'(by decide), liftSeeds33[19]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked845 : row845.checked bank845 = true := by decide +kernel

def row846 : ShortRow := ⟨39880512055, [8], true, [7469836305728, 7486273962753, 7486273963266, 7486451647760, 7924462814592, 8053311833348], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank846 : Array TriangleSevenLiftSeed := #[liftSeeds26[13]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked846 : row846.checked bank846 = true := by decide +kernel

def row847 : ShortRow := ⟨39880514063, [3], true, [5270746202696, 7880444248712, 7906710340105, 7906710340618, 7906711077400, 8008823129100], [], [(8, 0), (40, 0), (264, 0), (296, 1)]⟩
def bank847 : Array TriangleSevenLiftSeed := #[liftSeeds17[25]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked847 : row847.checked bank847 = true := by decide +kernel

def row848 : ShortRow := ⟨39880514071, [3], true, [7469769458760, 7880444249224, 7906710340105, 7906710340618, 7906711077912, 8008823129100], [], [(8, 0), (40, 1), (264, 2), (296, 2)]⟩
def bank848 : Array TriangleSevenLiftSeed := #[liftSeeds1[11]'(by decide), liftSeeds5[9]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked848 : row848.checked bank848 = true := by decide +kernel

def row849 : ShortRow := ⟨39880514079, [3], true, [5270746202696, 7880444248712, 7906710340105, 7906710340618, 7906711077400, 8008823129100], [], [(8, 0), (40, 0), (264, 1), (296, 1)]⟩
def bank849 : Array TriangleSevenLiftSeed := #[liftSeeds17[25]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked849 : row849.checked bank849 = true := by decide +kernel

def row850 : ShortRow := ⟨39880514095, [3], true, [5270746202696, 7880444248712, 7906710340105, 7906710340618, 7906711077400, 8008823129100], [], [(8, 0), (40, 0), (264, 0), (296, 1)]⟩
def bank850 : Array TriangleSevenLiftSeed := #[liftSeeds17[25]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked850 : row850.checked bank850 = true := by decide +kernel

def row851 : ShortRow := ⟨39880514103, [3], true, [7469769458760, 7880444249224, 7906710340105, 7906710340618, 7906711077912, 8008823129100], [], [(8, 0), (40, 1), (264, 2), (296, 2)]⟩
def bank851 : Array TriangleSevenLiftSeed := #[liftSeeds1[11]'(by decide), liftSeeds5[9]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked851 : row851.checked bank851 = true := by decide +kernel

def row852 : ShortRow := ⟨39881032215, [3], true, [7880444249224, 7906679620648, 7906710340105, 7906710340618, 7906711077912, 8034997797956, 8053311833348], [], [(8, 0), (12, 0), (72, 1), (264, 2), (328, 2)]⟩
def bank852 : Array TriangleSevenLiftSeed := #[liftSeeds1[11]'(by decide), liftSeeds0[5]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked852 : row852.checked bank852 = true := by decide +kernel

def row853 : ShortRow := ⟨39881032223, [8], true, [5020492972801, 5854288577282, 7922821137168, 7923324453664, 7924462814080, 8053311832836], [], [(256, 0), (264, 1), (320, 0), (328, 1)]⟩
def bank853 : Array TriangleSevenLiftSeed := #[liftSeeds26[13]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked853 : row853.checked bank853 = true := by decide +kernel

def row854 : ShortRow := ⟨39897285143, [7], true, [7880444249224, 7908356687040, 7924462814592, 4995867820577, 7906720908336, 8027045004324], [519], [(128, 0), (129, 0), (130, 0), (131, 1), (132, 0), (133, 2), (134, 3), (144, 4), (145, 4), (146, 4), (147, 4), (148, 4), (149, 4), (150, 4), (160, 0), (162, 5)]⟩
def bank854 : Array TriangleSevenLiftSeed := #[liftSeeds6[23]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds0[7]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked854 : row854.checked bank854 = true := by decide +kernel

def row855 : ShortRow := ⟨39897285151, [7], true, [7880444248712, 7908356686528, 7924462814080, 4995867820577, 5828021748258, 7906720907824, 8027045003812], [519], [(128, 0), (129, 0), (130, 0), (131, 1), (132, 0), (133, 2), (134, 3), (144, 4), (145, 4), (146, 4), (147, 4), (148, 4), (149, 4), (150, 4), (160, 0)]⟩
def bank855 : Array TriangleSevenLiftSeed := #[liftSeeds6[23]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked855 : row855.checked bank855 = true := by decide +kernel

def row856 : ShortRow := ⟨39930839575, [0], true, [4994226144001, 4995865854529, 4995867820577, 7906710340105], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 4), (21, 5), (129, 6), (131, 7), (133, 8), (145, 9), (147, 9), (149, 9)]⟩
def bank856 : Array TriangleSevenLiftSeed := #[liftSeeds0[26]'(by decide), liftSeeds1[3]'(by decide), liftSeeds1[6]'(by decide), liftSeeds2[24]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds7[6]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked856 : row856.checked bank856 = true := by decide +kernel

def row857 : ShortRow := ⟨39930839583, [3], true, [7880444248712, 7880475705928, 7906710340105, 7906710340618, 7906711077400, 8027045003812, 8053311832836], [], [(8, 0), (12, 1), (40, 2), (264, 3), (296, 3)]⟩
def bank857 : Array TriangleSevenLiftSeed := #[liftSeeds17[21]'(by decide), liftSeeds1[26]'(by decide), liftSeeds5[9]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked857 : row857.checked bank857 = true := by decide +kernel

def row858 : ShortRow := ⟨39930839607, [3], true, [7880444249224, 7880475706440, 7906710340105, 7906710340618, 7906711077912, 8027045004324, 8053311833348], [], [(8, 0), (12, 1), (40, 2), (264, 3), (296, 3)]⟩
def bank858 : Array TriangleSevenLiftSeed := #[liftSeeds17[22]'(by decide), liftSeeds1[26]'(by decide), liftSeeds5[9]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked858 : row858.checked bank858 = true := by decide +kernel

def row859 : ShortRow := ⟨39930839703, [5], true, [4995867820577, 7906720785448, 7906720908336, 7906846737504, 8027045004324, 7924462814592], [], [(32, 0), (34, 1), (160, 2), (162, 1), (288, 3), (290, 1)]⟩
def bank859 : Array TriangleSevenLiftSeed := #[liftSeeds21[10]'(by decide), liftSeeds21[28]'(by decide), liftSeeds8[14]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked859 : row859.checked bank859 = true := by decide +kernel

def row860 : ShortRow := ⟨39930841615, [3], true, [7880444248712, 7880475705928, 7906710340105, 7906710340618, 7906711077400, 8008823129100], [], [(8, 0), (40, 1), (264, 2), (296, 3)]⟩
def bank860 : Array TriangleSevenLiftSeed := #[liftSeeds17[23]'(by decide), liftSeeds21[31]'(by decide), liftSeeds9[0]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked860 : row860.checked bank860 = true := by decide +kernel

def row861 : ShortRow := ⟨39930841623, [3], true, [7880444249224, 7880475706440, 7906710340105, 7906710340618, 7906711077912, 8008823129100], [], [(8, 0), (40, 1), (264, 2), (296, 2)]⟩
def bank861 : Array TriangleSevenLiftSeed := #[liftSeeds17[24]'(by decide), liftSeeds5[9]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked861 : row861.checked bank861 = true := by decide +kernel

def row862 : ShortRow := ⟨39930841631, [3], true, [7880444248712, 7880475705928, 7906710340105, 7906710340618, 7906711077400, 8008823129100], [], [(8, 0), (40, 1), (264, 2), (296, 2)]⟩
def bank862 : Array TriangleSevenLiftSeed := #[liftSeeds17[24]'(by decide), liftSeeds5[9]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked862 : row862.checked bank862 = true := by decide +kernel

def row863 : ShortRow := ⟨39930841647, [3], true, [7880444248712, 7880475705928, 7906710340105, 7906710340618, 7906711077400, 8008823129100], [], [(8, 0), (40, 1), (264, 2), (296, 3)]⟩
def bank863 : Array TriangleSevenLiftSeed := #[liftSeeds17[23]'(by decide), liftSeeds21[31]'(by decide), liftSeeds9[0]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked863 : row863.checked bank863 = true := by decide +kernel

def row864 : ShortRow := ⟨39930841655, [3], true, [7880444249224, 7880475706440, 7906710340105, 7906710340618, 7906711077912, 8008823129100], [], [(8, 0), (40, 1), (264, 2), (296, 2)]⟩
def bank864 : Array TriangleSevenLiftSeed := #[liftSeeds17[24]'(by decide), liftSeeds5[9]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked864 : row864.checked bank864 = true := by decide +kernel

def row865 : ShortRow := ⟨39930841751, [3], true, [7880444249224, 7880475706440, 7906710340105, 7906710340618, 7906711077912, 7906720785448, 8008823129100], [], [(8, 0), (264, 1)]⟩
def bank865 : Array TriangleSevenLiftSeed := #[liftSeeds17[24]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked865 : row865.checked bank865 = true := by decide +kernel

def row866 : ShortRow := ⟨39930842647, [3], true, [5036705759768, 5809799873034, 7879470793352, 7906710340105, 7906842559048, 8008823128588], [], [(8, 0), (40, 1), (264, 2), (296, 2)]⟩
def bank866 : Array TriangleSevenLiftSeed := #[liftSeeds17[24]'(by decide), liftSeeds5[9]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked866 : row866.checked bank866 = true := by decide +kernel

def row867 : ShortRow := ⟨39930842655, [3], true, [5809799873034, 7880444248712, 7880475705928, 7906710340105, 7906711077400, 8008823128588], [], [(8, 0), (40, 1), (264, 2), (296, 2)]⟩
def bank867 : Array TriangleSevenLiftSeed := #[liftSeeds17[24]'(by decide), liftSeeds5[9]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked867 : row867.checked bank867 = true := by decide +kernel

def row868 : ShortRow := ⟨39930842679, [3], true, [5036705759768, 5809799873034, 7879470793352, 7906710340105, 7906842559048, 8008823128588], [], [(8, 0), (40, 1), (264, 2), (296, 2)]⟩
def bank868 : Array TriangleSevenLiftSeed := #[liftSeeds17[24]'(by decide), liftSeeds5[9]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked868 : row868.checked bank868 = true := by decide +kernel

def row869 : ShortRow := ⟨39930843671, [8], true, [4994226144001, 7486451647760, 7923959498048, 7924462814592, 8053311833348, 7906710340618], [], [(256, 0), (258, 1), (264, 2), (288, 3), (290, 4), (296, 2)]⟩
def bank869 : Array TriangleSevenLiftSeed := #[liftSeeds26[14]'(by decide), liftSeeds9[7]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked869 : row869.checked bank869 = true := by decide +kernel

def row870 : ShortRow := ⟨39930843679, [8], true, [4994226144001, 5854288577282, 7486451647248, 7923959497536, 7924462814080, 8053311832836], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank870 : Array TriangleSevenLiftSeed := #[liftSeeds26[14]'(by decide), liftSeeds33[19]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked870 : row870.checked bank870 = true := by decide +kernel

def row871 : ShortRow := ⟨39930843703, [8], true, [4994226144001, 7193249400066, 7486451647760, 7923959498048, 7924462814592, 8053311833348], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank871 : Array TriangleSevenLiftSeed := #[liftSeeds26[14]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked871 : row871.checked bank871 = true := by decide +kernel

def row872 : ShortRow := ⟨39930843799, [3], true, [7486451524872, 7880444249224, 7880475706440, 7906710340105, 7906710340618, 7906711077912, 7906720785448], [], [(8, 0), (12, 1)]⟩
def bank872 : Array TriangleSevenLiftSeed := #[liftSeeds30[16]'(by decide), liftSeeds1[16]'(by decide)]
theorem checked872 : row872.checked bank872 = true := by decide +kernel

def row873 : ShortRow := ⟨39930845711, [3], true, [7880444248712, 7880475705928, 7906710340105, 7906710340618, 7906711077400, 8008823129100], [], [(8, 0), (40, 1), (264, 2), (296, 3)]⟩
def bank873 : Array TriangleSevenLiftSeed := #[liftSeeds17[23]'(by decide), liftSeeds21[31]'(by decide), liftSeeds9[0]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked873 : row873.checked bank873 = true := by decide +kernel

def row874 : ShortRow := ⟨39930845719, [3], true, [7880444249224, 7880475706440, 7906710340105, 7906710340618, 7906711077912, 8008823129100], [], [(8, 0), (40, 1), (264, 2), (296, 2)]⟩
def bank874 : Array TriangleSevenLiftSeed := #[liftSeeds17[24]'(by decide), liftSeeds5[9]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked874 : row874.checked bank874 = true := by decide +kernel

def row875 : ShortRow := ⟨39930845727, [3], true, [7880444248712, 7880475705928, 7906710340105, 7906710340618, 7906711077400, 8008823129100], [], [(8, 0), (40, 1), (264, 2), (296, 2)]⟩
def bank875 : Array TriangleSevenLiftSeed := #[liftSeeds17[24]'(by decide), liftSeeds5[9]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked875 : row875.checked bank875 = true := by decide +kernel

def row876 : ShortRow := ⟨39930845743, [3], true, [7880444248712, 7880475705928, 7906710340105, 7906710340618, 7906711077400, 8008823129100], [], [(8, 0), (40, 1), (264, 2), (296, 3)]⟩
def bank876 : Array TriangleSevenLiftSeed := #[liftSeeds17[23]'(by decide), liftSeeds21[31]'(by decide), liftSeeds9[0]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked876 : row876.checked bank876 = true := by decide +kernel

def row877 : ShortRow := ⟨39930845751, [3], true, [7880444249224, 7880475706440, 7906710340105, 7906710340618, 7906711077912, 8008823129100], [], [(8, 0), (40, 1), (264, 2), (296, 2)]⟩
def bank877 : Array TriangleSevenLiftSeed := #[liftSeeds17[24]'(by decide), liftSeeds5[9]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked877 : row877.checked bank877 = true := by decide +kernel

def row878 : ShortRow := ⟨39947616791, [3], true, [7880444249224, 7880475706440, 7906710340105, 7906710340618, 7906711077912, 8027045004324, 8053311833348], [], [(8, 0), (12, 0), (40, 1), (264, 2), (296, 2)]⟩
def bank878 : Array TriangleSevenLiftSeed := #[liftSeeds1[11]'(by decide), liftSeeds5[9]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked878 : row878.checked bank878 = true := by decide +kernel

def row879 : ShortRow := ⟨39947616799, [8], true, [5020492972801, 5854288577282, 7922821137168, 7923959497536, 7924462814080, 8053311832836], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank879 : Array TriangleSevenLiftSeed := #[liftSeeds26[13]'(by decide), liftSeeds33[19]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked879 : row879.checked bank879 = true := by decide +kernel

def row880 : ShortRow := ⟨39947616823, [8], true, [5020492972801, 7219516228866, 7922821137680, 7923959498048, 7924462814592, 8053311833348], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank880 : Array TriangleSevenLiftSeed := #[liftSeeds26[13]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked880 : row880.checked bank880 = true := by decide +kernel

def row881 : ShortRow := ⟨39947618831, [3], true, [7880444248712, 7880475705928, 7906710340105, 7906710340618, 7906711077400, 8008823129100], [], [(8, 0), (40, 0), (264, 0), (296, 1)]⟩
def bank881 : Array TriangleSevenLiftSeed := #[liftSeeds17[25]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked881 : row881.checked bank881 = true := by decide +kernel

def row882 : ShortRow := ⟨39947618839, [3], true, [7880444249224, 7880475706440, 7906710340105, 7906710340618, 7906711077912, 8008823129100], [], [(8, 0), (40, 1), (264, 2), (296, 2)]⟩
def bank882 : Array TriangleSevenLiftSeed := #[liftSeeds1[11]'(by decide), liftSeeds5[9]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked882 : row882.checked bank882 = true := by decide +kernel

def row883 : ShortRow := ⟨39947618847, [3], true, [7880444248712, 7880475705928, 7906710340105, 7906710340618, 7906711077400, 8008823129100], [], [(8, 0), (40, 0), (264, 1), (296, 1)]⟩
def bank883 : Array TriangleSevenLiftSeed := #[liftSeeds17[25]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked883 : row883.checked bank883 = true := by decide +kernel

def row884 : ShortRow := ⟨39947618863, [3], true, [7880444248712, 7880475705928, 7906710340105, 7906710340618, 7906711077400, 8008823129100], [], [(8, 0), (40, 0), (264, 0), (296, 1)]⟩
def bank884 : Array TriangleSevenLiftSeed := #[liftSeeds17[25]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked884 : row884.checked bank884 = true := by decide +kernel

def row885 : ShortRow := ⟨39947618871, [3], true, [7880444249224, 7880475706440, 7906710340105, 7906710340618, 7906711077912, 8008823129100], [], [(8, 0), (40, 1), (264, 2), (296, 2)]⟩
def bank885 : Array TriangleSevenLiftSeed := #[liftSeeds1[11]'(by decide), liftSeeds5[9]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked885 : row885.checked bank885 = true := by decide +kernel

def row886 : ShortRow := ⟨39947619863, [3], true, [5809799873034, 7879470793352, 7882490692120, 7906710340105, 7906842559048, 8008823128588], [], [(8, 0), (40, 1), (264, 2), (296, 2)]⟩
def bank886 : Array TriangleSevenLiftSeed := #[liftSeeds1[11]'(by decide), liftSeeds5[9]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked886 : row886.checked bank886 = true := by decide +kernel

def row887 : ShortRow := ⟨39947619871, [3], true, [5809799873034, 7880444248712, 7880475705928, 7906710340105, 7906711077400, 8008823128588], [], [(8, 0), (40, 0), (264, 1), (296, 1)]⟩
def bank887 : Array TriangleSevenLiftSeed := #[liftSeeds17[25]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked887 : row887.checked bank887 = true := by decide +kernel

def row888 : ShortRow := ⟨39947619895, [3], true, [5809799873034, 7879470793352, 7882490692120, 7906710340105, 7906842559048, 8008823128588], [], [(8, 0), (40, 1), (264, 2), (296, 2)]⟩
def bank888 : Array TriangleSevenLiftSeed := #[liftSeeds1[11]'(by decide), liftSeeds5[9]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked888 : row888.checked bank888 = true := by decide +kernel

def row889 : ShortRow := ⟨39947620887, [8], true, [7486273962753, 7486273963266, 7486451647760, 7923959498048, 7924462814592, 8053311833348], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank889 : Array TriangleSevenLiftSeed := #[liftSeeds26[13]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked889 : row889.checked bank889 = true := by decide +kernel

def row890 : ShortRow := ⟨39947620895, [8], true, [5854288577282, 7486273962753, 7486451647248, 7923959497536, 7924462814080, 8053311832836], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank890 : Array TriangleSevenLiftSeed := #[liftSeeds26[13]'(by decide), liftSeeds33[19]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked890 : row890.checked bank890 = true := by decide +kernel

def row891 : ShortRow := ⟨39947620919, [8], true, [7486273962753, 7486273963266, 7486451647760, 7923959498048, 7924462814592, 8053311833348], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank891 : Array TriangleSevenLiftSeed := #[liftSeeds26[13]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked891 : row891.checked bank891 = true := by decide +kernel

def row892 : ShortRow := ⟨39947622927, [3], true, [7880444248712, 7880475705928, 7906710340105, 7906710340618, 7906711077400, 8008823129100], [], [(8, 0), (40, 0), (264, 0), (296, 1)]⟩
def bank892 : Array TriangleSevenLiftSeed := #[liftSeeds17[25]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked892 : row892.checked bank892 = true := by decide +kernel

def row893 : ShortRow := ⟨39947622935, [3], true, [7880444249224, 7880475706440, 7906710340105, 7906710340618, 7906711077912, 8008823129100], [], [(8, 0), (40, 1), (264, 2), (296, 2)]⟩
def bank893 : Array TriangleSevenLiftSeed := #[liftSeeds1[11]'(by decide), liftSeeds5[9]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked893 : row893.checked bank893 = true := by decide +kernel

def row894 : ShortRow := ⟨39947622943, [3], true, [7880444248712, 7880475705928, 7906710340105, 7906710340618, 7906711077400, 8008823129100], [], [(8, 0), (40, 0), (264, 1), (296, 1)]⟩
def bank894 : Array TriangleSevenLiftSeed := #[liftSeeds17[25]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked894 : row894.checked bank894 = true := by decide +kernel

def row895 : ShortRow := ⟨39947622959, [3], true, [7880444248712, 7880475705928, 7906710340105, 7906710340618, 7906711077400, 8008823129100], [], [(8, 0), (40, 0), (264, 0), (296, 1)]⟩
def bank895 : Array TriangleSevenLiftSeed := #[liftSeeds17[25]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked895 : row895.checked bank895 = true := by decide +kernel

def row896 : ShortRow := ⟨39947622967, [3], true, [7880444249224, 7880475706440, 7906710340105, 7906710340618, 7906711077912, 8008823129100], [], [(8, 0), (40, 1), (264, 2), (296, 2)]⟩
def bank896 : Array TriangleSevenLiftSeed := #[liftSeeds1[11]'(by decide), liftSeeds5[9]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked896 : row896.checked bank896 = true := by decide +kernel

def row897 : ShortRow := ⟨40400601639, [3, 5, 6, 7, 8], false, [5707687084553, 7193249400066, 7193253455040, 7195361092656, 8008720524300, 7193249399553, 7194891076642, 7193249523072, 7193347826784, 7235626411032, 7194891076129, 7237268087944, 7906710340618], [519], [(36, 0), (40, 1), (65, 2), (66, 3), (67, 2), (68, 4), (69, 2), (70, 3), (72, 5), (80, 6), (81, 7), (82, 6), (83, 7), (84, 6), (85, 7), (86, 6), (129, 8), (130, 9), (131, 9), (132, 10), (133, 8), (134, 9), (144, 11), (145, 7), (146, 9), (147, 7), (148, 11), (149, 7), (150, 9), (160, 12), (164, 12), (260, 13), (264, 14), (272, 15), (276, 15), (288, 16), (292, 0), (296, 1), (320, 17), (324, 18), (328, 14), (336, 6), (340, 6)]⟩
def bank897 : Array TriangleSevenLiftSeed := #[liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds5[15]'(by decide), liftSeeds23[7]'(by decide), liftSeeds23[15]'(by decide), liftSeeds6[1]'(by decide), liftSeeds6[12]'(by decide), liftSeeds2[25]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds25[6]'(by decide), liftSeeds8[12]'(by decide), liftSeeds25[11]'(by decide), liftSeeds27[11]'(by decide), liftSeeds33[20]'(by decide), liftSeeds33[2]'(by decide), liftSeeds9[23]'(by decide), liftSeeds28[10]'(by decide), liftSeeds33[5]'(by decide)]
theorem checked897 : row897.checked bank897 = true := by decide +kernel

def row898 : ShortRow := ⟨40400601647, [0, 3, 5, 6, 7], false, [5681420993160, 5707697652272, 7193249399553, 5707823481440, 7906710340618, 5709333430976, 8053311832836, 5707687084553, 5828021748258, 5707687821848, 5725439558528, 8027045003812, 5854288577282, 7194891076129, 8008720524300], [519], [(3, 0), (5, 1), (17, 2), (19, 2), (21, 2), (40, 3), (65, 4), (66, 5), (67, 5), (68, 6), (69, 4), (70, 5), (72, 7), (80, 8), (81, 2), (82, 9), (83, 2), (84, 8), (85, 2), (86, 9), (129, 10), (130, 11), (131, 11), (132, 12), (133, 12), (134, 12), (144, 13), (145, 2), (146, 9), (147, 2), (148, 12), (149, 2), (150, 9), (160, 14), (264, 15), (288, 16), (296, 16), (320, 17), (328, 15), (336, 8)]⟩
def bank898 : Array TriangleSevenLiftSeed := #[liftSeeds13[14]'(by decide), liftSeeds15[21]'(by decide), liftSeeds2[25]'(by decide), liftSeeds5[7]'(by decide), liftSeeds5[15]'(by decide), liftSeeds5[16]'(by decide), liftSeeds23[9]'(by decide), liftSeeds6[0]'(by decide), liftSeeds6[12]'(by decide), liftSeeds3[8]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds8[2]'(by decide), liftSeeds8[11]'(by decide), liftSeeds25[11]'(by decide), liftSeeds33[20]'(by decide), liftSeeds9[22]'(by decide), liftSeeds27[18]'(by decide)]
theorem checked898 : row898.checked bank898 = true := by decide +kernel

def row899 : ShortRow := ⟨40400601655, [3, 4, 5, 6, 7], false, [4995867820577, 7880444249224, 7193249400066, 7906711077912, 7908356687040, 8027045004324, 4994226144001, 7906710340618, 7906720908336, 8053311833348, 7906846737504, 5707687084553, 7924462814592, 7194891076642, 8008720524300], [519], [(17, 0), (18, 1), (19, 0), (20, 2), (21, 0), (22, 3), (40, 4), (65, 5), (66, 6), (67, 5), (68, 7), (69, 5), (70, 7), (72, 8), (80, 9), (81, 5), (82, 9), (83, 5), (84, 7), (85, 5), (86, 7), (129, 10), (130, 11), (131, 12), (132, 13), (133, 14), (134, 11), (144, 15), (145, 15), (146, 15), (147, 15), (148, 15), (149, 15), (150, 15), (160, 16), (264, 17), (272, 18), (288, 19), (296, 17), (320, 20), (328, 17), (336, 18)]⟩
def bank899 : Array TriangleSevenLiftSeed := #[liftSeeds2[25]'(by decide), liftSeeds3[9]'(by decide), liftSeeds19[20]'(by decide), liftSeeds3[30]'(by decide), liftSeeds5[7]'(by decide), liftSeeds0[3]'(by decide), liftSeeds23[7]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[12]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds7[25]'(by decide), liftSeeds25[4]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide), liftSeeds25[11]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds0[10]'(by decide), liftSeeds9[24]'(by decide)]
theorem checked899 : row899.checked bank899 = true := by decide +kernel

def row900 : ShortRow := ⟨40400601679, [1, 2, 3, 5, 7], false, [5681420993160, 5707697652272, 5854288577282, 5707687084553, 5709333430976, 8027045003812, 8053311832836, 5707687821848, 5707823481440, 5725439558528, 5828021748258, 7906710340618, 5707697529384, 8008720524300], [519], [(3, 0), (5, 1), (6, 2), (18, 3), (19, 3), (20, 4), (21, 4), (22, 3), (33, 5), (66, 6), (67, 6), (68, 7), (69, 7), (70, 6), (72, 8), (82, 3), (83, 3), (84, 7), (85, 7), (86, 3), (129, 9), (130, 10), (131, 10), (132, 11), (133, 11), (134, 11), (144, 12), (145, 12), (146, 3), (147, 3), (148, 11), (149, 11), (150, 3), (160, 13), (161, 5), (264, 14), (288, 15), (289, 5), (328, 8)]⟩
def bank900 : Array TriangleSevenLiftSeed := #[liftSeeds12[26]'(by decide), liftSeeds15[21]'(by decide), liftSeeds16[18]'(by decide), liftSeeds3[8]'(by decide), liftSeeds3[26]'(by decide), liftSeeds21[27]'(by decide), liftSeeds5[16]'(by decide), liftSeeds23[9]'(by decide), liftSeeds6[0]'(by decide), liftSeeds24[24]'(by decide), liftSeeds7[20]'(by decide), liftSeeds8[2]'(by decide), liftSeeds8[11]'(by decide), liftSeeds25[12]'(by decide), liftSeeds9[18]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked900 : row900.checked bank900 = true := by decide +kernel

def row901 : ShortRow := ⟨40400601895, [0, 3, 5, 6, 8], false, [5707687084553, 7193249400066, 7193253455040, 7195361092656, 8008720524300, 7193249399553, 7194891076642, 7193249523072, 7193347826784, 7235626411032, 7194891076129, 7237268087944, 7324210111528, 7906710340618], [519, 788], [(3, 0), (5, 1), (17, 2), (19, 2), (21, 2), (36, 3), (65, 4), (66, 5), (67, 4), (68, 6), (69, 4), (70, 5), (72, 7), (80, 8), (81, 2), (82, 8), (83, 2), (84, 8), (85, 2), (86, 8), (129, 9), (131, 10), (133, 9), (145, 2), (147, 2), (149, 2), (160, 11), (164, 11), (260, 12), (264, 13), (272, 14), (288, 15), (292, 3), (320, 16), (324, 17), (328, 13), (336, 8)]⟩
def bank901 : Array TriangleSevenLiftSeed := #[liftSeeds12[27]'(by decide), liftSeeds15[3]'(by decide), liftSeeds2[25]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[15]'(by decide), liftSeeds23[7]'(by decide), liftSeeds32[4]'(by decide), liftSeeds6[1]'(by decide), liftSeeds6[12]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds25[11]'(by decide), liftSeeds27[2]'(by decide), liftSeeds33[20]'(by decide), liftSeeds33[2]'(by decide), liftSeeds9[23]'(by decide), liftSeeds27[20]'(by decide), liftSeeds33[5]'(by decide)]
theorem checked901 : row901.checked bank901 = true := by decide +kernel

def row902 : ShortRow := ⟨40400602639, [1], true, [5809799873034, 5828021748258, 5854288577282, 5709333430976], [519], [(2, 0), (3, 1), (6, 0), (18, 2), (19, 2), (22, 2), (66, 3), (67, 3), (70, 3), (82, 2), (83, 2), (86, 2), (130, 4), (131, 4), (134, 5), (146, 2), (147, 2), (150, 2)]⟩
def bank902 : Array TriangleSevenLiftSeed := #[liftSeeds11[11]'(by decide), liftSeeds12[28]'(by decide), liftSeeds3[8]'(by decide), liftSeeds5[16]'(by decide), liftSeeds7[20]'(by decide), liftSeeds8[2]'(by decide)]
theorem checked902 : row902.checked bank902 = true := by decide +kernel

def row903 : ShortRow := ⟨40400602663, [5], true, [7194891076129, 7194891076642, 7194891567712, 7195361092656, 5680447537800, 7194960380800, 8008823128588], [], [(32, 0), (36, 1), (40, 2), (160, 3), (164, 3), (288, 4), (292, 1), (296, 2)]⟩
def bank903 : Array TriangleSevenLiftSeed := #[liftSeeds21[11]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide), liftSeeds9[23]'(by decide)]
theorem checked903 : row903.checked bank903 = true := by decide +kernel

def row904 : ShortRow := ⟨40400602671, [5], true, [5707697652272, 5707823481440, 5828021748258, 7194891076129, 8027045003812, 5681420993160, 5725439558528], [], [(32, 0), (40, 1), (160, 2), (288, 3), (296, 3)]⟩
def bank904 : Array TriangleSevenLiftSeed := #[liftSeeds21[11]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked904 : row904.checked bank904 = true := by decide +kernel

def row905 : ShortRow := ⟨40400602679, [5], true, [4995867820577, 4995868312160, 7194891076642, 7906720908336, 8027045004324, 4995937125248, 5680447537800], [], [(32, 0), (40, 1), (160, 2), (288, 3), (296, 4)]⟩
def bank905 : Array TriangleSevenLiftSeed := #[liftSeeds21[11]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide), liftSeeds0[10]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked905 : row905.checked bank905 = true := by decide +kernel

def row906 : ShortRow := ⟨40400602703, [1], true, [5809799873034, 5828021748258, 5854288577282, 5709333430976], [519], [(2, 0), (3, 1), (6, 2), (18, 3), (19, 3), (22, 3), (66, 4), (67, 4), (70, 4), (82, 3), (83, 3), (86, 3), (130, 5), (131, 5), (134, 6), (146, 3), (147, 3), (150, 3)]⟩
def bank906 : Array TriangleSevenLiftSeed := #[liftSeeds11[11]'(by decide), liftSeeds12[26]'(by decide), liftSeeds16[18]'(by decide), liftSeeds3[8]'(by decide), liftSeeds5[16]'(by decide), liftSeeds7[20]'(by decide), liftSeeds8[2]'(by decide)]
theorem checked906 : row906.checked bank906 = true := by decide +kernel

def row907 : ShortRow := ⟨40400605711, [5], true, [5707697652272, 5707823481440, 5828021748258, 8027045003812, 5681420993160, 5707687084553, 5725439558528], [], [(32, 0), (33, 1), (40, 0), (160, 0), (161, 1), (288, 2), (289, 1), (296, 2)]⟩
def bank907 : Array TriangleSevenLiftSeed := #[liftSeeds21[12]'(by decide), liftSeeds21[27]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked907 : row907.checked bank907 = true := by decide +kernel

def row908 : ShortRow := ⟨40400605719, [5], true, [4995867820577, 7906720908336, 7906846737504, 8027045004324, 7880444249224, 7906710340618, 7924462814592], [], [(32, 0), (34, 1), (40, 2), (160, 0), (162, 1), (288, 3), (290, 1), (296, 4)]⟩
def bank908 : Array TriangleSevenLiftSeed := #[liftSeeds21[13]'(by decide), liftSeeds21[28]'(by decide), liftSeeds5[9]'(by decide), liftSeeds0[10]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked908 : row908.checked bank908 = true := by decide +kernel

def row909 : ShortRow := ⟨40400605727, [5], true, [4995867820577, 5707697652272, 5707823481440, 5828021748258, 8027045003812, 5681420993160, 5725439558528], [], [(32, 0), (40, 1), (160, 0), (288, 2), (296, 3)]⟩
def bank909 : Array TriangleSevenLiftSeed := #[liftSeeds21[12]'(by decide), liftSeeds5[9]'(by decide), liftSeeds9[22]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked909 : row909.checked bank909 = true := by decide +kernel

def row910 : ShortRow := ⟨40400605735, [1], true, [7193249400066, 7194891076642, 7906710340618, 7193253455040], [519], [(2, 0), (3, 0), (6, 0), (18, 1), (19, 2), (22, 1), (66, 3), (67, 4), (70, 3), (82, 5), (83, 2), (86, 5), (130, 6), (131, 6), (134, 6), (146, 6), (147, 2), (150, 6)]⟩
def bank910 : Array TriangleSevenLiftSeed := #[liftSeeds11[12]'(by decide), liftSeeds3[9]'(by decide), liftSeeds2[25]'(by decide), liftSeeds23[7]'(by decide), liftSeeds5[15]'(by decide), liftSeeds6[12]'(by decide), liftSeeds7[21]'(by decide)]
theorem checked910 : row910.checked bank910 = true := by decide +kernel

def row911 : ShortRow := ⟨40400605743, [5], true, [5707697652272, 5707823481440, 5828021748258, 7194891076129, 8027045003812, 5681420993160, 5725439558528], [], [(32, 0), (40, 1), (160, 2), (288, 3), (296, 3)]⟩
def bank911 : Array TriangleSevenLiftSeed := #[liftSeeds21[12]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked911 : row911.checked bank911 = true := by decide +kernel

def row912 : ShortRow := ⟨40400605751, [5], true, [4995867820577, 7194891076642, 7906720908336, 7906846737504, 8027045004324, 7880444249224, 7924462814592], [], [(32, 0), (40, 1), (160, 2), (288, 3), (296, 4)]⟩
def bank912 : Array TriangleSevenLiftSeed := #[liftSeeds21[13]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide), liftSeeds0[10]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked912 : row912.checked bank912 = true := by decide +kernel

def row913 : ShortRow := ⟨40400605991, [0], true, [5707687084553, 7193249399553, 7194891076129, 7193253455040], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 3), (21, 3), (65, 4), (67, 4), (69, 4), (81, 3), (83, 3), (85, 3), (129, 5), (131, 6), (133, 5), (145, 3), (147, 3), (149, 3)]⟩
def bank913 : Array TriangleSevenLiftSeed := #[liftSeeds28[19]'(by decide), liftSeeds12[27]'(by decide), liftSeeds15[3]'(by decide), liftSeeds2[25]'(by decide), liftSeeds5[15]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide)]
theorem checked913 : row913.checked bank913 = true := by decide +kernel

def row914 : ShortRow := ⟨40400606735, [5], true, [5707697652272, 5707823481440, 5828021748258, 8027045003812, 5681420993160, 5707687084553, 5725439558528], [], [(32, 0), (33, 1), (40, 0), (160, 0), (161, 1), (288, 2), (289, 1), (296, 2)]⟩
def bank914 : Array TriangleSevenLiftSeed := #[liftSeeds21[12]'(by decide), liftSeeds21[27]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked914 : row914.checked bank914 = true := by decide +kernel

def row915 : ShortRow := ⟨40400606743, [5], true, [4995867820577, 4995868312160, 7906720908336, 8027045004324, 4995937125248, 5809799873034, 5680447537800], [], [(32, 0), (34, 1), (40, 2), (160, 0), (162, 1), (288, 3), (290, 1), (296, 4)]⟩
def bank915 : Array TriangleSevenLiftSeed := #[liftSeeds21[13]'(by decide), liftSeeds21[28]'(by decide), liftSeeds5[9]'(by decide), liftSeeds0[10]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked915 : row915.checked bank915 = true := by decide +kernel

def row916 : ShortRow := ⟨40400606751, [5], true, [4995867820577, 5707697652272, 5707823481440, 5828021748258, 8027045003812, 5681420993160, 5725439558528], [], [(32, 0), (40, 1), (160, 0), (288, 2), (296, 3)]⟩
def bank916 : Array TriangleSevenLiftSeed := #[liftSeeds21[12]'(by decide), liftSeeds5[9]'(by decide), liftSeeds9[22]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked916 : row916.checked bank916 = true := by decide +kernel

def row917 : ShortRow := ⟨40400606759, [5], true, [7194891076129, 7194891076642, 7194891567712, 7195361092656, 5680447537800, 7194960380800, 8008823128588], [], [(32, 0), (36, 1), (40, 2), (160, 3), (164, 3), (288, 4), (292, 1), (296, 2)]⟩
def bank917 : Array TriangleSevenLiftSeed := #[liftSeeds21[11]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide), liftSeeds9[23]'(by decide)]
theorem checked917 : row917.checked bank917 = true := by decide +kernel

def row918 : ShortRow := ⟨40400606767, [5], true, [5707697652272, 5707823481440, 5828021748258, 7194891076129, 8027045003812, 5681420993160, 5725439558528], [], [(32, 0), (40, 1), (160, 2), (288, 3), (296, 3)]⟩
def bank918 : Array TriangleSevenLiftSeed := #[liftSeeds21[12]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked918 : row918.checked bank918 = true := by decide +kernel

def row919 : ShortRow := ⟨40400606775, [5], true, [4995867820577, 4995868312160, 7194891076642, 7906720908336, 8027045004324, 4995937125248, 5680447537800], [], [(32, 0), (40, 1), (160, 2), (288, 3), (296, 4)]⟩
def bank919 : Array TriangleSevenLiftSeed := #[liftSeeds21[13]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide), liftSeeds0[10]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked919 : row919.checked bank919 = true := by decide +kernel

def row920 : ShortRow := ⟨40400607759, [5], true, [5707697652272, 5707823481440, 5828021748258, 8027045003812, 5681420993160, 5707687084553, 5725439558528], [], [(32, 0), (33, 1), (40, 2), (160, 0), (161, 1), (288, 3), (289, 1), (296, 3)]⟩
def bank920 : Array TriangleSevenLiftSeed := #[liftSeeds21[12]'(by decide), liftSeeds21[27]'(by decide), liftSeeds21[31]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked920 : row920.checked bank920 = true := by decide +kernel

def row921 : ShortRow := ⟨40400607783, [5], true, [7194891076129, 7194891076642, 7194891568224, 7195361092656, 7194960381312, 8008823129100, 7879470793864], [], [(32, 0), (36, 1), (40, 2), (160, 3), (164, 3), (288, 4), (292, 1), (296, 2)]⟩
def bank921 : Array TriangleSevenLiftSeed := #[liftSeeds31[19]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide), liftSeeds9[23]'(by decide)]
theorem checked921 : row921.checked bank921 = true := by decide +kernel

def row922 : ShortRow := ⟨40400607791, [5], true, [5707697652272, 5707823481440, 5828021748258, 7194891076129, 8027045003812, 5681420993160, 5725439558528], [], [(32, 0), (40, 1), (160, 2), (288, 3), (296, 3)]⟩
def bank922 : Array TriangleSevenLiftSeed := #[liftSeeds21[12]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked922 : row922.checked bank922 = true := by decide +kernel

def row923 : ShortRow := ⟨40400607799, [5], true, [4995867820577, 7194891076642, 7906720908336, 7906846737504, 8027045004324, 7880444249224, 7924462814592], [], [(32, 0), (40, 1), (160, 2), (288, 3), (296, 4)]⟩
def bank923 : Array TriangleSevenLiftSeed := #[liftSeeds21[13]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide), liftSeeds0[10]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked923 : row923.checked bank923 = true := by decide +kernel

def row924 : ShortRow := ⟨40400634383, [1, 2, 3, 5, 7], false, [5681420993160, 5707697652272, 5854288577282, 5707687084553, 5709333430976, 8027045003812, 8053311832836, 5707687821848, 5707823481440, 5725439558528, 5828021748258, 7906710340618, 8008720524300], [519], [(3, 0), (5, 1), (6, 2), (18, 3), (19, 3), (20, 4), (21, 4), (22, 3), (33, 5), (40, 6), (66, 7), (67, 7), (68, 8), (69, 8), (70, 7), (72, 9), (82, 3), (83, 3), (84, 8), (85, 8), (86, 3), (129, 10), (130, 11), (131, 11), (132, 12), (133, 12), (134, 12), (144, 13), (145, 13), (146, 3), (147, 3), (148, 12), (149, 12), (150, 3), (160, 14), (161, 5), (264, 15), (288, 16), (289, 5), (296, 16), (328, 9)]⟩
def bank924 : Array TriangleSevenLiftSeed := #[liftSeeds13[2]'(by decide), liftSeeds15[21]'(by decide), liftSeeds30[3]'(by decide), liftSeeds3[8]'(by decide), liftSeeds3[26]'(by decide), liftSeeds21[27]'(by decide), liftSeeds22[21]'(by decide), liftSeeds5[16]'(by decide), liftSeeds23[9]'(by decide), liftSeeds6[0]'(by decide), liftSeeds24[24]'(by decide), liftSeeds7[20]'(by decide), liftSeeds8[2]'(by decide), liftSeeds8[11]'(by decide), liftSeeds25[15]'(by decide), liftSeeds9[18]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked924 : row924.checked bank924 = true := by decide +kernel

def row925 : ShortRow := ⟨40400635407, [5], true, [5707697652272, 5707823481440, 5828021748258, 8027045003812, 5681420993160, 5707687084553, 5725439558528], [], [(32, 0), (33, 1), (40, 2), (160, 3), (161, 1), (288, 4), (289, 1), (296, 4)]⟩
def bank925 : Array TriangleSevenLiftSeed := #[liftSeeds31[20]'(by decide), liftSeeds21[27]'(by decide), liftSeeds22[21]'(by decide), liftSeeds25[15]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked925 : row925.checked bank925 = true := by decide +kernel

def row926 : ShortRow := ⟨40400732711, [0, 3, 5, 7, 8], false, [5707687084553, 7193249400066, 7193253455040, 7195361092656, 8008720524300, 7193249399553, 7194891076642, 7193249523072, 7193347826784, 7235626411032, 7194891076129, 7237268087944, 7906710340618], [519], [(3, 0), (5, 1), (17, 2), (19, 2), (21, 2), (36, 3), (40, 4), (65, 5), (67, 5), (69, 5), (72, 6), (81, 2), (83, 2), (85, 2), (129, 7), (130, 8), (131, 8), (132, 9), (133, 7), (134, 8), (144, 10), (145, 2), (146, 8), (147, 2), (148, 10), (149, 2), (150, 8), (160, 11), (164, 11), (260, 12), (264, 13), (272, 14), (276, 14), (288, 15), (292, 3), (296, 4), (320, 16), (324, 17), (328, 13), (336, 18), (340, 18)]⟩
def bank926 : Array TriangleSevenLiftSeed := #[liftSeeds29[7]'(by decide), liftSeeds29[22]'(by decide), liftSeeds2[25]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds5[15]'(by decide), liftSeeds6[1]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds25[6]'(by decide), liftSeeds8[12]'(by decide), liftSeeds25[11]'(by decide), liftSeeds27[6]'(by decide), liftSeeds33[20]'(by decide), liftSeeds33[2]'(by decide), liftSeeds9[23]'(by decide), liftSeeds27[31]'(by decide), liftSeeds33[5]'(by decide), liftSeeds6[12]'(by decide)]
theorem checked926 : row926.checked bank926 = true := by decide +kernel

def row927 : ShortRow := ⟨40400736807, [5], true, [7193347826784, 7194891076129, 7194891076642, 7195361092656, 7193249523072, 8008720524300, 7486472660104], [], [(32, 0), (36, 1), (40, 2), (160, 3), (164, 3), (288, 4), (292, 1), (296, 2)]⟩
def bank927 : Array TriangleSevenLiftSeed := #[liftSeeds31[21]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide), liftSeeds9[23]'(by decide)]
theorem checked927 : row927.checked bank927 = true := by decide +kernel

def row928 : ShortRow := ⟨40401125903, [7], true, [5681420993160, 5709301973664, 5709333430976, 5725439558528], [519], [(128, 0), (129, 1), (130, 2), (131, 2), (132, 3), (133, 3), (134, 3), (144, 4), (145, 4), (146, 5), (147, 5), (148, 3), (149, 3), (150, 5)]⟩
def bank928 : Array TriangleSevenLiftSeed := #[liftSeeds24[9]'(by decide), liftSeeds24[24]'(by decide), liftSeeds7[20]'(by decide), liftSeeds8[2]'(by decide), liftSeeds8[11]'(by decide), liftSeeds3[8]'(by decide)]
theorem checked928 : row928.checked bank928 = true := by decide +kernel

def row929 : ShortRow := ⟨40417378831, [3], true, [5681420993160, 5707687084553, 5707687821848, 7906710340618, 8010362201100, 5707823481440], [], [(8, 0), (40, 0), (72, 0), (264, 0), (296, 1), (328, 0)]⟩
def bank929 : Array TriangleSevenLiftSeed := #[liftSeeds17[25]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked929 : row929.checked bank929 = true := by decide +kernel

def row930 : ShortRow := ⟨40417378855, [3], true, [5707687084553, 7235626411032, 7237268087944, 7906710340618, 8010362201100, 7219652011104], [], [(8, 0), (40, 1), (72, 2), (264, 3), (296, 1), (328, 3)]⟩
def bank930 : Array TriangleSevenLiftSeed := #[liftSeeds17[26]'(by decide), liftSeeds5[7]'(by decide), liftSeeds6[1]'(by decide), liftSeeds33[20]'(by decide)]
theorem checked930 : row930.checked bank930 = true := by decide +kernel

def row931 : ShortRow := ⟨40417378863, [3], true, [5681420993160, 5707687084553, 5707687821848, 7906710340618, 8010362201100, 5707823481440], [], [(8, 0), (40, 1), (72, 0), (264, 2), (296, 3), (328, 2)]⟩
def bank931 : Array TriangleSevenLiftSeed := #[liftSeeds17[25]'(by decide), liftSeeds5[7]'(by decide), liftSeeds33[20]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked931 : row931.checked bank931 = true := by decide +kernel

def row932 : ShortRow := ⟨40417378871, [3], true, [5707687084553, 7880444249224, 7906710340618, 7906711077912, 8010362201100, 7906846737504], [], [(8, 0), (40, 1), (72, 2), (264, 3), (296, 3), (328, 3)]⟩
def bank932 : Array TriangleSevenLiftSeed := #[liftSeeds1[11]'(by decide), liftSeeds5[7]'(by decide), liftSeeds0[5]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked932 : row932.checked bank932 = true := by decide +kernel

def row933 : ShortRow := ⟨40417379855, [3], true, [5681420993160, 5707687084553, 5707687821848, 5707819303496, 5809799873034, 8008823128588], [], [(8, 0), (40, 0), (264, 0), (296, 1)]⟩
def bank933 : Array TriangleSevenLiftSeed := #[liftSeeds17[25]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked933 : row933.checked bank933 = true := by decide +kernel

def row934 : ShortRow := ⟨40417379879, [3], true, [5680447537800, 5683467436568, 5707687084553, 5707819303496, 5809799873034, 8008823128588], [], [(8, 0), (40, 1), (264, 2), (296, 1)]⟩
def bank934 : Array TriangleSevenLiftSeed := #[liftSeeds17[15]'(by decide), liftSeeds5[7]'(by decide), liftSeeds33[20]'(by decide)]
theorem checked934 : row934.checked bank934 = true := by decide +kernel

def row935 : ShortRow := ⟨40417379887, [3], true, [5681420993160, 5707687084553, 5707687821848, 5707819303496, 5809799873034, 8008823128588], [], [(8, 0), (40, 1), (264, 2), (296, 3)]⟩
def bank935 : Array TriangleSevenLiftSeed := #[liftSeeds17[25]'(by decide), liftSeeds5[7]'(by decide), liftSeeds33[20]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked935 : row935.checked bank935 = true := by decide +kernel

def row936 : ShortRow := ⟨40417379895, [3], true, [5680447537800, 5683467436568, 5707687084553, 5707819303496, 5809799873034, 8008823128588], [], [(8, 0), (40, 1), (264, 2), (296, 2)]⟩
def bank936 : Array TriangleSevenLiftSeed := #[liftSeeds1[11]'(by decide), liftSeeds5[7]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked936 : row936.checked bank936 = true := by decide +kernel

def row937 : ShortRow := ⟨40417382927, [3], true, [5681420993160, 5707687084553, 5707687821848, 7469769458248, 7906710340618, 8010362201100], [], [(8, 0), (40, 0), (264, 0), (296, 1)]⟩
def bank937 : Array TriangleSevenLiftSeed := #[liftSeeds17[25]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked937 : row937.checked bank937 = true := by decide +kernel

def row938 : ShortRow := ⟨40417382935, [3], true, [5707687084553, 7469769458760, 7880444249224, 7906710340618, 7906711077912, 8010362201100], [], [(8, 0), (40, 1), (264, 2), (296, 2)]⟩
def bank938 : Array TriangleSevenLiftSeed := #[liftSeeds1[11]'(by decide), liftSeeds5[9]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked938 : row938.checked bank938 = true := by decide +kernel

def row939 : ShortRow := ⟨40417382943, [3], true, [5681420993160, 5707687084553, 5707687821848, 7469769458248, 7906710340618, 8010362201100], [], [(8, 0), (40, 0), (264, 1), (296, 1)]⟩
def bank939 : Array TriangleSevenLiftSeed := #[liftSeeds17[25]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked939 : row939.checked bank939 = true := by decide +kernel

def row940 : ShortRow := ⟨40417382951, [3], true, [5707687084553, 7467151991880, 7486283916312, 7486472660104, 7906710340618, 8010362201100], [], [(8, 0), (40, 1), (264, 2), (296, 1)]⟩
def bank940 : Array TriangleSevenLiftSeed := #[liftSeeds17[18]'(by decide), liftSeeds5[7]'(by decide), liftSeeds33[20]'(by decide)]
theorem checked940 : row940.checked bank940 = true := by decide +kernel

def row941 : ShortRow := ⟨40417382959, [3], true, [5681420993160, 5707687084553, 5707687821848, 7469769458248, 7906710340618, 8010362201100], [], [(8, 0), (40, 1), (264, 2), (296, 3)]⟩
def bank941 : Array TriangleSevenLiftSeed := #[liftSeeds17[25]'(by decide), liftSeeds5[7]'(by decide), liftSeeds33[20]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked941 : row941.checked bank941 = true := by decide +kernel

def row942 : ShortRow := ⟨40417382967, [3], true, [5707687084553, 7469769458760, 7880444249224, 7906710340618, 7906711077912, 8010362201100], [], [(8, 0), (40, 1), (264, 2), (296, 2)]⟩
def bank942 : Array TriangleSevenLiftSeed := #[liftSeeds1[11]'(by decide), liftSeeds5[7]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked942 : row942.checked bank942 = true := by decide +kernel

def row943 : ShortRow := ⟨40417383951, [3], true, [5681420993160, 5707687084553, 5707687821848, 5809799873034, 7469769458248, 8008823128588], [], [(8, 0), (40, 0), (264, 0), (296, 1)]⟩
def bank943 : Array TriangleSevenLiftSeed := #[liftSeeds17[25]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked943 : row943.checked bank943 = true := by decide +kernel

def row944 : ShortRow := ⟨40417383959, [3], true, [5680447537800, 5683467436568, 5707687084553, 5707819303496, 5809799873034, 8008823128588], [], [(8, 0), (40, 1), (264, 2), (296, 2)]⟩
def bank944 : Array TriangleSevenLiftSeed := #[liftSeeds1[11]'(by decide), liftSeeds5[9]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked944 : row944.checked bank944 = true := by decide +kernel

def row945 : ShortRow := ⟨40417383967, [3], true, [5681420993160, 5707687084553, 5707687821848, 5809799873034, 7469769458248, 8008823128588], [], [(8, 0), (40, 0), (264, 1), (296, 1)]⟩
def bank945 : Array TriangleSevenLiftSeed := #[liftSeeds17[25]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked945 : row945.checked bank945 = true := by decide +kernel

def row946 : ShortRow := ⟨40417383975, [3], true, [5680447537800, 5683467436568, 5707687084553, 5707819303496, 5809799873034, 8008823128588], [], [(8, 0), (40, 1), (264, 2), (296, 1)]⟩
def bank946 : Array TriangleSevenLiftSeed := #[liftSeeds17[18]'(by decide), liftSeeds5[7]'(by decide), liftSeeds33[20]'(by decide)]
theorem checked946 : row946.checked bank946 = true := by decide +kernel

def row947 : ShortRow := ⟨40417383983, [3], true, [5681420993160, 5707687084553, 5707687821848, 5809799873034, 7469769458248, 8008823128588], [], [(8, 0), (40, 1), (264, 2), (296, 3)]⟩
def bank947 : Array TriangleSevenLiftSeed := #[liftSeeds17[25]'(by decide), liftSeeds5[7]'(by decide), liftSeeds33[20]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked947 : row947.checked bank947 = true := by decide +kernel

def row948 : ShortRow := ⟨40417383991, [3], true, [5680447537800, 5683467436568, 5707687084553, 5707819303496, 5809799873034, 8008823128588], [], [(8, 0), (40, 1), (264, 2), (296, 2)]⟩
def bank948 : Array TriangleSevenLiftSeed := #[liftSeeds1[11]'(by decide), liftSeeds5[7]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked948 : row948.checked bank948 = true := by decide +kernel

def row949 : ShortRow := ⟨40417384975, [3], true, [5270746202696, 5681420993160, 5707687084553, 5707687821848, 7906710340618, 8008823129100], [], [(8, 0), (40, 0), (264, 0), (296, 1)]⟩
def bank949 : Array TriangleSevenLiftSeed := #[liftSeeds17[25]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked949 : row949.checked bank949 = true := by decide +kernel

def row950 : ShortRow := ⟨40417384999, [3], true, [5707687084553, 7879470793864, 7882490692632, 7906710340618, 7906842559560, 8008823129100], [], [(8, 0), (40, 1), (264, 2), (296, 1)]⟩
def bank950 : Array TriangleSevenLiftSeed := #[liftSeeds17[18]'(by decide), liftSeeds5[7]'(by decide), liftSeeds33[20]'(by decide)]
theorem checked950 : row950.checked bank950 = true := by decide +kernel

def row951 : ShortRow := ⟨40417385007, [3], true, [5270746202696, 5681420993160, 5707687084553, 5707687821848, 7906710340618, 8008823129100], [], [(8, 0), (40, 1), (264, 2), (296, 3)]⟩
def bank951 : Array TriangleSevenLiftSeed := #[liftSeeds17[25]'(by decide), liftSeeds5[7]'(by decide), liftSeeds33[20]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked951 : row951.checked bank951 = true := by decide +kernel

def row952 : ShortRow := ⟨40417385015, [3], true, [5707687084553, 7469769458760, 7880444249224, 7906710340618, 7906711077912, 8008823129100], [], [(8, 0), (40, 1), (264, 2), (296, 2)]⟩
def bank952 : Array TriangleSevenLiftSeed := #[liftSeeds1[11]'(by decide), liftSeeds5[7]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked952 : row952.checked bank952 = true := by decide +kernel

def row953 : ShortRow := ⟨40417903119, [3], true, [5681420993160, 5707656364584, 5707687084553, 5707687821848, 7906710340618, 8010362201100], [], [(8, 0), (72, 0), (264, 0), (328, 0)]⟩
def bank953 : Array TriangleSevenLiftSeed := #[liftSeeds17[25]'(by decide)]
theorem checked953 : row953.checked bank953 = true := by decide +kernel

def row954 : ShortRow := ⟨40434156047, [7], true, [5681420993160, 5709333430976, 5725439558528, 5707697652272, 5828021748258, 8027045003812], [519], [(128, 0), (129, 1), (130, 2), (131, 2), (132, 3), (133, 3), (134, 3), (144, 4), (145, 4), (146, 5), (147, 5), (148, 3), (149, 3), (150, 5), (160, 0), (161, 6)]⟩
def bank954 : Array TriangleSevenLiftSeed := #[liftSeeds24[10]'(by decide), liftSeeds24[24]'(by decide), liftSeeds7[20]'(by decide), liftSeeds8[2]'(by decide), liftSeeds8[11]'(by decide), liftSeeds3[8]'(by decide), liftSeeds21[27]'(by decide)]
theorem checked954 : row954.checked bank954 = true := by decide +kernel

def row955 : ShortRow := ⟨40467710479, [1], true, [5828021748258, 5836074811970, 5854288577282, 7906710340618], [519], [(2, 0), (3, 1), (6, 2), (18, 3), (19, 3), (22, 3), (130, 4), (131, 4), (134, 5), (146, 3), (147, 3), (150, 3)]⟩
def bank955 : Array TriangleSevenLiftSeed := #[liftSeeds11[13]'(by decide), liftSeeds13[9]'(by decide), liftSeeds16[21]'(by decide), liftSeeds3[8]'(by decide), liftSeeds7[20]'(by decide), liftSeeds8[2]'(by decide)]
theorem checked955 : row955.checked bank955 = true := by decide +kernel

def row956 : ShortRow := ⟨40467710503, [5], true, [7193347826784, 7194891076129, 7194891076642, 7195361092656, 7193249523072, 8008720524300, 7237268087944], [], [(32, 0), (36, 1), (40, 2), (160, 3), (164, 3), (288, 4), (292, 1), (296, 2)]⟩
def bank956 : Array TriangleSevenLiftSeed := #[liftSeeds21[14]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide), liftSeeds9[23]'(by decide)]
theorem checked956 : row956.checked bank956 = true := by decide +kernel

def row957 : ShortRow := ⟨40467710511, [3], true, [5681420993160, 5681452450376, 5707687084553, 5707687821848, 7906710340618, 8008720524300], [], [(8, 0), (40, 1), (264, 2), (296, 3)]⟩
def bank957 : Array TriangleSevenLiftSeed := #[liftSeeds30[17]'(by decide), liftSeeds5[7]'(by decide), liftSeeds33[20]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked957 : row957.checked bank957 = true := by decide +kernel

def row958 : ShortRow := ⟨40467710519, [3], true, [5707687084553, 7880444249224, 7880475706440, 7906710340618, 7906711077912, 8008720524300], [], [(8, 0), (40, 1), (264, 2), (296, 2)]⟩
def bank958 : Array TriangleSevenLiftSeed := #[liftSeeds17[22]'(by decide), liftSeeds5[7]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked958 : row958.checked bank958 = true := by decide +kernel

def row959 : ShortRow := ⟨40467710543, [5], true, [5707697529384, 5707697652272, 5707823481440, 5828021748258, 8027045003812, 5725439558528], [], [(32, 0), (33, 1), (160, 2), (161, 1), (288, 3), (289, 1)]⟩
def bank959 : Array TriangleSevenLiftSeed := #[liftSeeds31[22]'(by decide), liftSeeds21[27]'(by decide), liftSeeds25[12]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked959 : row959.checked bank959 = true := by decide +kernel

def row960 : ShortRow := ⟨40467710759, [5], true, [7193347826784, 7194891076129, 7194891076642, 7195361092656, 7324210111528, 7193249523072], [], [(32, 0), (36, 1), (160, 2), (164, 2), (288, 3), (292, 1)]⟩
def bank960 : Array TriangleSevenLiftSeed := #[liftSeeds21[14]'(by decide), liftSeeds21[29]'(by decide), liftSeeds25[11]'(by decide), liftSeeds9[23]'(by decide)]
theorem checked960 : row960.checked bank960 = true := by decide +kernel

def row961 : ShortRow := ⟨40467711503, [3], true, [5681420993160, 5681452450376, 5707687084553, 5707687821848, 5809799873034, 8008823128588], [], [(8, 0), (40, 0), (264, 0), (296, 1)]⟩
def bank961 : Array TriangleSevenLiftSeed := #[liftSeeds30[18]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked961 : row961.checked bank961 = true := by decide +kernel

def row962 : ShortRow := ⟨40467711527, [3], true, [5680447537800, 5707687084553, 5707819303496, 5809799873034, 7235729015320, 8008823128588], [], [(8, 0), (40, 1), (264, 2), (296, 1)]⟩
def bank962 : Array TriangleSevenLiftSeed := #[liftSeeds30[19]'(by decide), liftSeeds5[7]'(by decide), liftSeeds33[20]'(by decide)]
theorem checked962 : row962.checked bank962 = true := by decide +kernel

def row963 : ShortRow := ⟨40467711535, [3], true, [5681420993160, 5681452450376, 5707687084553, 5707687821848, 5809799873034, 8008823128588], [], [(8, 0), (40, 1), (264, 2), (296, 3)]⟩
def bank963 : Array TriangleSevenLiftSeed := #[liftSeeds30[18]'(by decide), liftSeeds5[7]'(by decide), liftSeeds33[20]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked963 : row963.checked bank963 = true := by decide +kernel

def row964 : ShortRow := ⟨40467711543, [3], true, [5036705759768, 5680447537800, 5707687084553, 5707819303496, 5809799873034, 8008823128588], [], [(8, 0), (40, 1), (264, 2), (296, 2)]⟩
def bank964 : Array TriangleSevenLiftSeed := #[liftSeeds17[22]'(by decide), liftSeeds5[7]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked964 : row964.checked bank964 = true := by decide +kernel

def row965 : ShortRow := ⟨40467711567, [3], true, [5681420993160, 5681452450376, 5707687084553, 5707687821848, 5707697529384, 5809799873034, 8008823128588], [], [(8, 0), (264, 0)]⟩
def bank965 : Array TriangleSevenLiftSeed := #[liftSeeds30[18]'(by decide)]
theorem checked965 : row965.checked bank965 = true := by decide +kernel

def row966 : ShortRow := ⟨40467714575, [3], true, [5681420993160, 5681452450376, 5707687084553, 5707687821848, 7906710340618, 8008720524300], [], [(8, 0), (40, 1), (264, 2), (296, 3)]⟩
def bank966 : Array TriangleSevenLiftSeed := #[liftSeeds30[20]'(by decide), liftSeeds21[12]'(by decide), liftSeeds26[9]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked966 : row966.checked bank966 = true := by decide +kernel

def row967 : ShortRow := ⟨40467714583, [3], true, [5707687084553, 7880444249224, 7880475706440, 7906710340618, 7906711077912, 8008720524300], [], [(8, 0), (40, 1), (264, 2), (296, 2)]⟩
def bank967 : Array TriangleSevenLiftSeed := #[liftSeeds30[21]'(by decide), liftSeeds5[9]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked967 : row967.checked bank967 = true := by decide +kernel

def row968 : ShortRow := ⟨40467714591, [3], true, [5681420993160, 5681452450376, 5707687084553, 5707687821848, 7906710340618, 8008720524300], [], [(8, 0), (40, 1), (264, 2), (296, 2)]⟩
def bank968 : Array TriangleSevenLiftSeed := #[liftSeeds30[21]'(by decide), liftSeeds5[9]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked968 : row968.checked bank968 = true := by decide +kernel

def row969 : ShortRow := ⟨40467714599, [3], true, [5707687084553, 7235626411032, 7486472660104, 7494525723720, 7906710340618, 8008720524300], [], [(8, 0), (40, 1), (264, 2), (296, 1)]⟩
def bank969 : Array TriangleSevenLiftSeed := #[liftSeeds30[22]'(by decide), liftSeeds5[7]'(by decide), liftSeeds33[20]'(by decide)]
theorem checked969 : row969.checked bank969 = true := by decide +kernel

def row970 : ShortRow := ⟨40467714607, [3], true, [5681420993160, 5681452450376, 5707687084553, 5707687821848, 7906710340618, 8008720524300], [], [(8, 0), (40, 1), (264, 2), (296, 3)]⟩
def bank970 : Array TriangleSevenLiftSeed := #[liftSeeds30[22]'(by decide), liftSeeds5[7]'(by decide), liftSeeds33[20]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked970 : row970.checked bank970 = true := by decide +kernel

def row971 : ShortRow := ⟨40467714615, [3], true, [5707687084553, 7880444249224, 7880475706440, 7906710340618, 7906711077912, 8008720524300], [], [(8, 0), (40, 1), (264, 2), (296, 2)]⟩
def bank971 : Array TriangleSevenLiftSeed := #[liftSeeds30[22]'(by decide), liftSeeds5[7]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked971 : row971.checked bank971 = true := by decide +kernel

def row972 : ShortRow := ⟨40467714855, [3], true, [5707687084553, 7235626411032, 7324210111528, 7486472660104, 7494525723720, 7906710340618, 8008720524300], [], [(8, 0), (264, 1)]⟩
def bank972 : Array TriangleSevenLiftSeed := #[liftSeeds30[22]'(by decide), liftSeeds33[20]'(by decide)]
theorem checked972 : row972.checked bank972 = true := by decide +kernel

def row973 : ShortRow := ⟨40467715599, [3], true, [5681420993160, 5681452450376, 5707687084553, 5707687821848, 5809799873034, 8008823128588], [], [(8, 0), (40, 1), (264, 2), (296, 3)]⟩
def bank973 : Array TriangleSevenLiftSeed := #[liftSeeds30[18]'(by decide), liftSeeds21[12]'(by decide), liftSeeds26[9]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked973 : row973.checked bank973 = true := by decide +kernel

def row974 : ShortRow := ⟨40467715607, [3], true, [5036705759768, 5680447537800, 5707687084553, 5707819303496, 5809799873034, 8008823128588], [], [(8, 0), (40, 1), (264, 2), (296, 2)]⟩
def bank974 : Array TriangleSevenLiftSeed := #[liftSeeds30[21]'(by decide), liftSeeds5[9]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked974 : row974.checked bank974 = true := by decide +kernel

def row975 : ShortRow := ⟨40467715615, [3], true, [5681420993160, 5681452450376, 5707687084553, 5707687821848, 5809799873034, 8008823128588], [], [(8, 0), (40, 1), (264, 2), (296, 2)]⟩
def bank975 : Array TriangleSevenLiftSeed := #[liftSeeds30[18]'(by decide), liftSeeds5[9]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked975 : row975.checked bank975 = true := by decide +kernel

def row976 : ShortRow := ⟨40467715623, [3], true, [5680447537800, 5707687084553, 5707819303496, 5809799873034, 7235729015320, 8008823128588], [], [(8, 0), (40, 1), (264, 2), (296, 1)]⟩
def bank976 : Array TriangleSevenLiftSeed := #[liftSeeds30[22]'(by decide), liftSeeds5[7]'(by decide), liftSeeds33[20]'(by decide)]
theorem checked976 : row976.checked bank976 = true := by decide +kernel

def row977 : ShortRow := ⟨40467715631, [3], true, [5681420993160, 5681452450376, 5707687084553, 5707687821848, 5809799873034, 8008823128588], [], [(8, 0), (40, 1), (264, 2), (296, 3)]⟩
def bank977 : Array TriangleSevenLiftSeed := #[liftSeeds30[22]'(by decide), liftSeeds5[7]'(by decide), liftSeeds33[20]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked977 : row977.checked bank977 = true := by decide +kernel

def row978 : ShortRow := ⟨40467715639, [3], true, [5036705759768, 5680447537800, 5707687084553, 5707819303496, 5809799873034, 8008823128588], [], [(8, 0), (40, 1), (264, 2), (296, 2)]⟩
def bank978 : Array TriangleSevenLiftSeed := #[liftSeeds30[22]'(by decide), liftSeeds5[7]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked978 : row978.checked bank978 = true := by decide +kernel

def row979 : ShortRow := ⟨40467716623, [3], true, [5681420993160, 5681452450376, 5707687084553, 5707687821848, 7906710340618, 8008823129100], [], [(8, 0), (40, 1), (264, 2), (296, 3)]⟩
def bank979 : Array TriangleSevenLiftSeed := #[liftSeeds17[23]'(by decide), liftSeeds21[31]'(by decide), liftSeeds9[0]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked979 : row979.checked bank979 = true := by decide +kernel

def row980 : ShortRow := ⟨40467716647, [3], true, [5707687084553, 7235729015832, 7879470793864, 7906710340618, 7906842559560, 8008823129100], [], [(8, 0), (40, 1), (264, 2), (296, 1)]⟩
def bank980 : Array TriangleSevenLiftSeed := #[liftSeeds30[22]'(by decide), liftSeeds5[7]'(by decide), liftSeeds33[20]'(by decide)]
theorem checked980 : row980.checked bank980 = true := by decide +kernel

def row981 : ShortRow := ⟨40467716655, [3], true, [5681420993160, 5681452450376, 5707687084553, 5707687821848, 7906710340618, 8008823129100], [], [(8, 0), (40, 1), (264, 2), (296, 3)]⟩
def bank981 : Array TriangleSevenLiftSeed := #[liftSeeds30[22]'(by decide), liftSeeds5[7]'(by decide), liftSeeds33[20]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked981 : row981.checked bank981 = true := by decide +kernel

def row982 : ShortRow := ⟨40467716663, [3], true, [5707687084553, 7880444249224, 7880475706440, 7906710340618, 7906711077912, 8008823129100], [], [(8, 0), (40, 1), (264, 2), (296, 2)]⟩
def bank982 : Array TriangleSevenLiftSeed := #[liftSeeds30[22]'(by decide), liftSeeds5[7]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked982 : row982.checked bank982 = true := by decide +kernel

def row983 : ShortRow := ⟨40484487695, [3], true, [5681420993160, 5681452450376, 5707687084553, 5707687821848, 7906710340618, 8010362201100], [], [(8, 0), (40, 0), (264, 0), (296, 1)]⟩
def bank983 : Array TriangleSevenLiftSeed := #[liftSeeds17[25]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked983 : row983.checked bank983 = true := by decide +kernel

def row984 : ShortRow := ⟨40484487719, [3], true, [5707687084553, 7235626411032, 7236764771400, 7237268087944, 7906710340618, 8010362201100], [], [(8, 0), (40, 1), (264, 2), (296, 1)]⟩
def bank984 : Array TriangleSevenLiftSeed := #[liftSeeds17[26]'(by decide), liftSeeds5[7]'(by decide), liftSeeds33[20]'(by decide)]
theorem checked984 : row984.checked bank984 = true := by decide +kernel

def row985 : ShortRow := ⟨40484487727, [3], true, [5681420993160, 5681452450376, 5707687084553, 5707687821848, 7906710340618, 8010362201100], [], [(8, 0), (40, 1), (264, 2), (296, 3)]⟩
def bank985 : Array TriangleSevenLiftSeed := #[liftSeeds17[25]'(by decide), liftSeeds5[7]'(by decide), liftSeeds33[20]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked985 : row985.checked bank985 = true := by decide +kernel

def row986 : ShortRow := ⟨40484487735, [3], true, [5707687084553, 7880444249224, 7880475706440, 7906710340618, 7906711077912, 8010362201100], [], [(8, 0), (40, 1), (264, 2), (296, 2)]⟩
def bank986 : Array TriangleSevenLiftSeed := #[liftSeeds1[11]'(by decide), liftSeeds5[7]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked986 : row986.checked bank986 = true := by decide +kernel

def row987 : ShortRow := ⟨40484488719, [3], true, [5681420993160, 5681452450376, 5707687084553, 5707687821848, 5809799873034, 8008823128588], [], [(8, 0), (40, 0), (264, 0), (296, 1)]⟩
def bank987 : Array TriangleSevenLiftSeed := #[liftSeeds17[25]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked987 : row987.checked bank987 = true := by decide +kernel

def row988 : ShortRow := ⟨40484488743, [3], true, [5680447537800, 5683467436568, 5707687084553, 5707819303496, 5809799873034, 8008823128588], [], [(8, 0), (40, 1), (264, 2), (296, 1)]⟩
def bank988 : Array TriangleSevenLiftSeed := #[liftSeeds17[15]'(by decide), liftSeeds5[7]'(by decide), liftSeeds33[20]'(by decide)]
theorem checked988 : row988.checked bank988 = true := by decide +kernel

def row989 : ShortRow := ⟨40484488751, [3], true, [5681420993160, 5681452450376, 5707687084553, 5707687821848, 5809799873034, 8008823128588], [], [(8, 0), (40, 1), (264, 2), (296, 3)]⟩
def bank989 : Array TriangleSevenLiftSeed := #[liftSeeds17[25]'(by decide), liftSeeds5[7]'(by decide), liftSeeds33[20]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked989 : row989.checked bank989 = true := by decide +kernel

def row990 : ShortRow := ⟨40484488759, [3], true, [5680447537800, 5683467436568, 5707687084553, 5707819303496, 5809799873034, 8008823128588], [], [(8, 0), (40, 1), (264, 2), (296, 2)]⟩
def bank990 : Array TriangleSevenLiftSeed := #[liftSeeds1[11]'(by decide), liftSeeds5[7]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked990 : row990.checked bank990 = true := by decide +kernel

def row991 : ShortRow := ⟨40484491791, [3], true, [5681420993160, 5681452450376, 5707687084553, 5707687821848, 7906710340618, 8010362201100], [], [(8, 0), (40, 0), (264, 0), (296, 1)]⟩
def bank991 : Array TriangleSevenLiftSeed := #[liftSeeds17[25]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked991 : row991.checked bank991 = true := by decide +kernel

def row992 : ShortRow := ⟨40484491799, [3], true, [5707687084553, 7880444249224, 7880475706440, 7906710340618, 7906711077912, 8010362201100], [], [(8, 0), (40, 1), (264, 2), (296, 2)]⟩
def bank992 : Array TriangleSevenLiftSeed := #[liftSeeds1[11]'(by decide), liftSeeds5[9]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked992 : row992.checked bank992 = true := by decide +kernel

def row993 : ShortRow := ⟨40484491807, [3], true, [5681420993160, 5681452450376, 5707687084553, 5707687821848, 7906710340618, 8010362201100], [], [(8, 0), (40, 0), (264, 1), (296, 1)]⟩
def bank993 : Array TriangleSevenLiftSeed := #[liftSeeds17[25]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked993 : row993.checked bank993 = true := by decide +kernel

def row994 : ShortRow := ⟨40484491815, [3], true, [5707687084553, 7486283916312, 7486472660104, 7494525723720, 7906710340618, 8010362201100], [], [(8, 0), (40, 1), (264, 2), (296, 1)]⟩
def bank994 : Array TriangleSevenLiftSeed := #[liftSeeds30[22]'(by decide), liftSeeds5[7]'(by decide), liftSeeds33[20]'(by decide)]
theorem checked994 : row994.checked bank994 = true := by decide +kernel

def row995 : ShortRow := ⟨40484491823, [3], true, [5681420993160, 5681452450376, 5707687084553, 5707687821848, 7906710340618, 8010362201100], [], [(8, 0), (40, 1), (264, 2), (296, 3)]⟩
def bank995 : Array TriangleSevenLiftSeed := #[liftSeeds17[25]'(by decide), liftSeeds5[7]'(by decide), liftSeeds33[20]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked995 : row995.checked bank995 = true := by decide +kernel

def row996 : ShortRow := ⟨40484491831, [3], true, [5707687084553, 7880444249224, 7880475706440, 7906710340618, 7906711077912, 8010362201100], [], [(8, 0), (40, 1), (264, 2), (296, 2)]⟩
def bank996 : Array TriangleSevenLiftSeed := #[liftSeeds1[11]'(by decide), liftSeeds5[7]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked996 : row996.checked bank996 = true := by decide +kernel

def row997 : ShortRow := ⟨40484492815, [3], true, [5681420993160, 5681452450376, 5707687084553, 5707687821848, 5809799873034, 8008823128588], [], [(8, 0), (40, 0), (264, 0), (296, 1)]⟩
def bank997 : Array TriangleSevenLiftSeed := #[liftSeeds17[25]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked997 : row997.checked bank997 = true := by decide +kernel

def row998 : ShortRow := ⟨40484492823, [3], true, [5680447537800, 5683467436568, 5707687084553, 5707819303496, 5809799873034, 8008823128588], [], [(8, 0), (40, 1), (264, 2), (296, 2)]⟩
def bank998 : Array TriangleSevenLiftSeed := #[liftSeeds1[11]'(by decide), liftSeeds5[9]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked998 : row998.checked bank998 = true := by decide +kernel

def row999 : ShortRow := ⟨40484492831, [3], true, [5681420993160, 5681452450376, 5707687084553, 5707687821848, 5809799873034, 8008823128588], [], [(8, 0), (40, 0), (264, 1), (296, 1)]⟩
def bank999 : Array TriangleSevenLiftSeed := #[liftSeeds17[25]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked999 : row999.checked bank999 = true := by decide +kernel

def row1000 : ShortRow := ⟨40484492839, [3], true, [5680447537800, 5683467436568, 5707687084553, 5707819303496, 5809799873034, 8008823128588], [], [(8, 0), (40, 1), (264, 2), (296, 1)]⟩
def bank1000 : Array TriangleSevenLiftSeed := #[liftSeeds30[22]'(by decide), liftSeeds5[7]'(by decide), liftSeeds33[20]'(by decide)]
theorem checked1000 : row1000.checked bank1000 = true := by decide +kernel

def row1001 : ShortRow := ⟨40484492847, [3], true, [5681420993160, 5681452450376, 5707687084553, 5707687821848, 5809799873034, 8008823128588], [], [(8, 0), (40, 1), (264, 2), (296, 2)]⟩
def bank1001 : Array TriangleSevenLiftSeed := #[liftSeeds17[25]'(by decide), liftSeeds5[7]'(by decide), liftSeeds33[20]'(by decide)]
theorem checked1001 : row1001.checked bank1001 = true := by decide +kernel

def row1002 : ShortRow := ⟨40484492855, [3], true, [5680447537800, 5683467436568, 5707687084553, 5707819303496, 5809799873034, 8008823128588], [], [(8, 0), (40, 1), (264, 2), (296, 2)]⟩
def bank1002 : Array TriangleSevenLiftSeed := #[liftSeeds1[11]'(by decide), liftSeeds5[7]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked1002 : row1002.checked bank1002 = true := by decide +kernel

def row1003 : ShortRow := ⟨40484493839, [3], true, [5681420993160, 5681452450376, 5707687084553, 5707687821848, 7906710340618, 8008823129100], [], [(8, 0), (40, 0), (264, 0), (296, 1)]⟩
def bank1003 : Array TriangleSevenLiftSeed := #[liftSeeds17[25]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked1003 : row1003.checked bank1003 = true := by decide +kernel

def row1004 : ShortRow := ⟨40484493863, [3], true, [5707687084553, 7879470793864, 7882490692632, 7906710340618, 7906842559560, 8008823129100], [], [(8, 0), (40, 1), (264, 2), (296, 1)]⟩
def bank1004 : Array TriangleSevenLiftSeed := #[liftSeeds30[22]'(by decide), liftSeeds5[7]'(by decide), liftSeeds33[20]'(by decide)]
theorem checked1004 : row1004.checked bank1004 = true := by decide +kernel

def row1005 : ShortRow := ⟨40484493871, [3], true, [5681420993160, 5681452450376, 5707687084553, 5707687821848, 7906710340618, 8008823129100], [], [(8, 0), (40, 1), (264, 2), (296, 2)]⟩
def bank1005 : Array TriangleSevenLiftSeed := #[liftSeeds17[25]'(by decide), liftSeeds5[7]'(by decide), liftSeeds33[20]'(by decide)]
theorem checked1005 : row1005.checked bank1005 = true := by decide +kernel

def row1006 : ShortRow := ⟨40484493879, [3], true, [5707687084553, 7880444249224, 7880475706440, 7906710340618, 7906711077912, 8008823129100], [], [(8, 0), (40, 1), (264, 2), (296, 2)]⟩
def bank1006 : Array TriangleSevenLiftSeed := #[liftSeeds1[11]'(by decide), liftSeeds5[7]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked1006 : row1006.checked bank1006 = true := by decide +kernel

def row1007 : ShortRow := ⟨44158698039, [3, 4, 6, 7, 8], false, [4994226144001, 7193316246594, 7889608148112, 7906710340105, 8053311833348, 7906720908336, 7906846737504, 7906710340618, 8036199072836, 7924462814592, 7906711077912, 4994292990529, 7193249400066, 7908356687040], [519], [(12, 0), (17, 1), (18, 2), (19, 3), (20, 4), (21, 5), (22, 6), (40, 7), (44, 8), (72, 9), (80, 10), (129, 11), (130, 12), (131, 13), (132, 14), (133, 15), (134, 16), (136, 17), (140, 17), (160, 18), (161, 19), (162, 20), (163, 19), (164, 18), (165, 19), (166, 20), (168, 17), (172, 17), (264, 21), (272, 22), (288, 23), (296, 21), (320, 24), (328, 21), (336, 22)]⟩
def bank1007 : Array TriangleSevenLiftSeed := #[liftSeeds1[28]'(by decide), liftSeeds2[11]'(by decide), liftSeeds2[30]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[27]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds5[10]'(by decide), liftSeeds31[29]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[2]'(by decide), liftSeeds6[26]'(by decide), liftSeeds7[11]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[5]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds32[13]'(by decide), liftSeeds8[13]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds0[10]'(by decide), liftSeeds9[24]'(by decide)]
theorem checked1007 : row1007.checked bank1007 = true := by decide +kernel

def row1008 : ShortRow := ⟨44158698135, [0], true, [4994226144001, 4994292990529, 7906710340105, 7889608148112, 7906720908336], [519], [(1, 0), (3, 0), (5, 0), (17, 0), (19, 1), (21, 2), (33, 3), (35, 3), (37, 3), (129, 4), (131, 5), (133, 6), (161, 3), (163, 3), (165, 3)]⟩
def bank1008 : Array TriangleSevenLiftSeed := #[liftSeeds0[27]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds6[27]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide)]
theorem checked1008 : row1008.checked bank1008 = true := by decide +kernel

def row1009 : ShortRow := ⟨35568960047, [1, 3, 5, 7, 8], false, [5434019316512, 7906710340105, 7908356686528, 5854288577282, 7906720907824, 7906710340618, 8053311832836, 7906846736992, 7906711077400, 7193249399553, 7908254082184, 7924462814080], [519, 582], [(3, 0), (6, 1), (12, 2), (18, 3), (19, 3), (22, 3), (33, 4), (34, 5), (35, 4), (36, 6), (37, 4), (38, 5), (40, 7), (44, 7), (66, 8), (67, 8), (72, 9), (76, 10), (82, 8), (83, 8), (129, 11), (130, 12), (131, 11), (132, 13), (133, 11), (134, 13), (144, 14), (145, 14), (146, 14), (147, 14), (148, 14), (149, 14), (150, 14), (160, 15), (161, 4), (162, 5), (163, 4), (164, 15), (165, 4), (166, 5), (264, 16), (272, 17), (320, 18), (328, 9), (336, 17)]⟩
def bank1009 : Array TriangleSevenLiftSeed := #[liftSeeds12[8]'(by decide), liftSeeds29[26]'(by decide), liftSeeds1[17]'(by decide), liftSeeds3[1]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds4[18]'(by decide), liftSeeds5[1]'(by decide), liftSeeds5[16]'(by decide), liftSeeds6[0]'(by decide), liftSeeds23[9]'(by decide), liftSeeds24[16]'(by decide), liftSeeds24[28]'(by decide), liftSeeds24[31]'(by decide), liftSeeds8[11]'(by decide), liftSeeds8[19]'(by decide), liftSeeds9[18]'(by decide), liftSeeds33[1]'(by decide), liftSeeds27[18]'(by decide)]
theorem checked1009 : row1009.checked bank1009 = true := by decide +kernel

def row1010 : ShortRow := ⟨35568960055, [0, 3, 5, 7, 8], false, [4994226144001, 7906710340618, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906846737504, 7906711077912, 7193249400066, 7908254082184, 7633042572576, 7924462814592], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (19, 4), (21, 5), (33, 6), (34, 7), (35, 6), (36, 8), (37, 6), (38, 7), (40, 9), (44, 8), (65, 10), (67, 10), (69, 10), (72, 11), (76, 12), (81, 10), (83, 10), (85, 10), (129, 13), (130, 14), (131, 15), (132, 16), (133, 17), (134, 18), (144, 19), (145, 19), (146, 19), (147, 19), (148, 19), (149, 19), (150, 19), (160, 20), (161, 6), (162, 7), (163, 6), (164, 8), (165, 6), (166, 7), (264, 21), (272, 22), (320, 23), (328, 21), (336, 22)]⟩
def bank1010 : Array TriangleSevenLiftSeed := #[liftSeeds12[2]'(by decide), liftSeeds14[7]'(by decide), liftSeeds1[18]'(by decide), liftSeeds2[17]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[2]'(by decide), liftSeeds0[3]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide), liftSeeds7[1]'(by decide), liftSeeds7[16]'(by decide), liftSeeds7[25]'(by decide), liftSeeds7[29]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds0[7]'(by decide), liftSeeds8[21]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds9[24]'(by decide)]
theorem checked1010 : row1010.checked bank1010 = true := by decide +kernel

def row1011 : ShortRow := ⟨35568960079, [8], true, [5434019316512, 5854288577282, 7924462814080, 8053311832836, 7906710340105, 7906711077400], [], [(256, 0), (257, 1), (264, 2), (272, 3), (273, 3), (320, 4), (321, 5), (328, 6), (336, 3), (337, 3)]⟩
def bank1011 : Array TriangleSevenLiftSeed := #[liftSeeds8[28]'(by decide), liftSeeds26[20]'(by decide), liftSeeds9[18]'(by decide), liftSeeds33[1]'(by decide), liftSeeds9[30]'(by decide), liftSeeds33[4]'(by decide), liftSeeds6[0]'(by decide)]
theorem checked1011 : row1011.checked bank1011 = true := by decide +kernel

def row1012 : ShortRow := ⟨35568960151, [0, 3, 5, 6, 8], false, [4994226144001, 7906710340618, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906846737504, 7906711077912, 7924462814592, 7906720785448, 7633042572576, 7908254082184], [519, 582], [(3, 0), (5, 1), (12, 2), (17, 3), (19, 4), (21, 5), (33, 6), (34, 7), (35, 6), (36, 8), (37, 6), (38, 7), (65, 9), (66, 10), (67, 9), (68, 11), (69, 9), (72, 12), (76, 11), (80, 13), (81, 9), (82, 14), (83, 9), (84, 11), (85, 9), (129, 15), (131, 16), (133, 17), (145, 18), (147, 18), (149, 18), (160, 19), (161, 6), (162, 7), (163, 6), (164, 8), (165, 6), (166, 7), (258, 20), (264, 21), (272, 22), (274, 22), (320, 23), (322, 20), (328, 21), (336, 22), (338, 22)]⟩
def bank1012 : Array TriangleSevenLiftSeed := #[liftSeeds12[3]'(by decide), liftSeeds14[8]'(by decide), liftSeeds1[18]'(by decide), liftSeeds2[17]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds0[3]'(by decide), liftSeeds32[2]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[9]'(by decide), liftSeeds6[16]'(by decide), liftSeeds7[1]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide), liftSeeds8[21]'(by decide), liftSeeds9[8]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds9[25]'(by decide)]
theorem checked1012 : row1012.checked bank1012 = true := by decide +kernel

def row1013 : ShortRow := ⟨35568960271, [1, 3, 5, 7, 8], false, [5434019316512, 7906710340105, 7908356686528, 5854288577282, 7906720907824, 7906710340618, 8053311832836, 7906846736992, 7906711077400, 7908254082184, 7924462814080, 7339850892040], [519, 582], [(3, 0), (6, 1), (12, 2), (18, 3), (19, 3), (22, 3), (33, 4), (34, 5), (35, 4), (36, 6), (37, 4), (38, 5), (40, 7), (44, 7), (66, 8), (67, 8), (72, 9), (76, 10), (82, 8), (83, 8), (129, 11), (130, 12), (131, 11), (132, 13), (133, 11), (134, 13), (144, 14), (145, 14), (146, 14), (147, 14), (148, 14), (149, 14), (150, 14), (160, 15), (161, 4), (162, 5), (163, 4), (164, 15), (165, 4), (166, 5), (257, 16), (272, 17), (273, 17), (320, 18), (321, 19), (336, 17), (337, 17)]⟩
def bank1013 : Array TriangleSevenLiftSeed := #[liftSeeds12[8]'(by decide), liftSeeds29[27]'(by decide), liftSeeds1[17]'(by decide), liftSeeds3[1]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds4[18]'(by decide), liftSeeds5[1]'(by decide), liftSeeds5[16]'(by decide), liftSeeds6[0]'(by decide), liftSeeds23[9]'(by decide), liftSeeds24[16]'(by decide), liftSeeds24[28]'(by decide), liftSeeds24[31]'(by decide), liftSeeds8[11]'(by decide), liftSeeds8[19]'(by decide), liftSeeds9[3]'(by decide), liftSeeds33[1]'(by decide), liftSeeds9[30]'(by decide), liftSeeds33[4]'(by decide)]
theorem checked1013 : row1013.checked bank1013 = true := by decide +kernel

def row1014 : ShortRow := ⟨35568960279, [0, 3, 5, 7, 8], false, [4994226144001, 7906710340618, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906846737504, 7906711077912, 7924462814592, 7908254082184, 7339850892552, 7633042572576], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (19, 4), (21, 5), (33, 6), (34, 7), (35, 6), (36, 8), (37, 6), (38, 7), (40, 9), (44, 8), (65, 10), (67, 10), (69, 10), (72, 11), (76, 12), (81, 10), (83, 10), (85, 10), (129, 13), (130, 14), (131, 15), (132, 16), (133, 17), (134, 18), (144, 19), (145, 19), (146, 19), (147, 19), (148, 19), (149, 19), (150, 19), (160, 20), (161, 6), (162, 7), (163, 6), (164, 8), (165, 6), (166, 7), (258, 21), (272, 22), (274, 22), (320, 23), (322, 21), (336, 22), (338, 22)]⟩
def bank1014 : Array TriangleSevenLiftSeed := #[liftSeeds28[26]'(by decide), liftSeeds29[11]'(by decide), liftSeeds1[18]'(by decide), liftSeeds2[17]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[2]'(by decide), liftSeeds0[3]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide), liftSeeds7[1]'(by decide), liftSeeds7[16]'(by decide), liftSeeds7[25]'(by decide), liftSeeds7[29]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds0[7]'(by decide), liftSeeds8[21]'(by decide), liftSeeds9[8]'(by decide), liftSeeds32[30]'(by decide), liftSeeds9[26]'(by decide)]
theorem checked1014 : row1014.checked bank1014 = true := by decide +kernel

def row1015 : ShortRow := ⟨35568960287, [5], true, [5434019316512, 7906720907824, 7906846736992, 7906710340105, 7906710340618, 7908254082184], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank1015 : Array TriangleSevenLiftSeed := #[liftSeeds19[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[2]'(by decide), liftSeeds8[21]'(by decide)]
theorem checked1015 : row1015.checked bank1015 = true := by decide +kernel

def row1016 : ShortRow := ⟨35568960303, [5], true, [5434019316512, 7906720907824, 7906846736992, 7906710340105, 7906710340618, 7908254082184], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 4), (160, 5), (161, 1), (162, 2), (163, 1), (164, 5), (165, 1), (166, 2)]⟩
def bank1016 : Array TriangleSevenLiftSeed := #[liftSeeds19[31]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds4[18]'(by decide), liftSeeds5[1]'(by decide), liftSeeds8[19]'(by decide)]
theorem checked1016 : row1016.checked bank1016 = true := by decide +kernel

def row1017 : ShortRow := ⟨35568960311, [7], true, [7908254082184, 7908356687040, 7924462814592, 7906720908336], [519], [(128, 0), (129, 1), (130, 2), (131, 3), (132, 4), (133, 5), (134, 6), (144, 7), (145, 7), (146, 7), (147, 7), (148, 7), (149, 7), (150, 7), (160, 8), (161, 9), (162, 10), (163, 9), (164, 11), (165, 9), (166, 10)]⟩
def bank1017 : Array TriangleSevenLiftSeed := #[liftSeeds23[29]'(by decide), liftSeeds7[1]'(by decide), liftSeeds7[16]'(by decide), liftSeeds7[25]'(by decide), liftSeeds7[29]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds0[7]'(by decide), liftSeeds8[21]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide)]
theorem checked1017 : row1017.checked bank1017 = true := by decide +kernel

def row1018 : ShortRow := ⟨35568960335, [8], true, [5434019316512, 5854288577282, 7339850892040, 7924462814080, 8053311832836], [], [(256, 0), (257, 1), (272, 2), (273, 2), (320, 3), (321, 4), (336, 2), (337, 2)]⟩
def bank1018 : Array TriangleSevenLiftSeed := #[liftSeeds8[28]'(by decide), liftSeeds26[20]'(by decide), liftSeeds33[1]'(by decide), liftSeeds9[30]'(by decide), liftSeeds33[4]'(by decide)]
theorem checked1018 : row1018.checked bank1018 = true := by decide +kernel

def row1019 : ShortRow := ⟨35568960407, [5], true, [7633042572576, 7906720785448, 7906720908336, 7906846737504], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (160, 4), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank1019 : Array TriangleSevenLiftSeed := #[liftSeeds20[1]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds8[21]'(by decide)]
theorem checked1019 : row1019.checked bank1019 = true := by decide +kernel

#print axioms checked680
#print axioms checked1019

end RamseyC11.CliqueProfiles.SevenBitmap
end

section
namespace RamseyC11.CliqueProfiles.SevenBitmap

open RamseyC9 K6EarCores SixEarExtension RamseyC11.CliqueProfiles.Ear3Length7

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 8192

def row1020 : ShortRow := ⟨35568962071, [5], true, [7633042572576, 7906720908336, 7906846737504, 7906710340105, 7906710340618, 7908254082184], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank1020 : Array TriangleSevenLiftSeed := #[liftSeeds20[5]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[2]'(by decide), liftSeeds8[21]'(by decide)]
theorem checked1020 : row1020.checked bank1020 = true := by decide +kernel

def row1021 : ShortRow := ⟨35568962199, [5], true, [7633042572576, 7906720785448, 7906720908336, 7906846737504], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (160, 4), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank1021 : Array TriangleSevenLiftSeed := #[liftSeeds20[5]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds8[21]'(by decide)]
theorem checked1021 : row1021.checked bank1021 = true := by decide +kernel

def row1022 : ShortRow := ⟨35568962327, [5], true, [7633042572576, 7906720908336, 7906846737504, 7906710340105, 7906710340618, 7908254082184], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank1022 : Array TriangleSevenLiftSeed := #[liftSeeds20[2]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[2]'(by decide), liftSeeds8[21]'(by decide)]
theorem checked1022 : row1022.checked bank1022 = true := by decide +kernel

def row1023 : ShortRow := ⟨35568962455, [5], true, [7633042572576, 7906720785448, 7906720908336, 7906846737504], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (160, 4), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank1023 : Array TriangleSevenLiftSeed := #[liftSeeds20[2]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds8[21]'(by decide)]
theorem checked1023 : row1023.checked bank1023 = true := by decide +kernel

def row1024 : ShortRow := ⟨35568964119, [0, 3, 4, 6, 8], false, [4994226144001, 7906710340618, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906846737504, 7486451647760, 7908254082184, 7633042572576, 7906711077912, 7467156169992, 7924462814592], [519, 582], [(3, 0), (5, 1), (12, 2), (17, 3), (18, 4), (19, 5), (20, 6), (21, 7), (22, 8), (33, 9), (35, 9), (37, 9), (40, 10), (44, 11), (65, 12), (66, 13), (67, 12), (68, 14), (69, 12), (72, 15), (76, 14), (80, 16), (81, 12), (82, 17), (83, 12), (84, 14), (85, 12), (129, 18), (131, 19), (133, 20), (144, 21), (145, 21), (146, 21), (147, 21), (148, 21), (149, 21), (150, 21), (161, 9), (163, 9), (165, 9), (258, 22), (320, 23), (322, 22)]⟩
def bank1024 : Array TriangleSevenLiftSeed := #[liftSeeds28[29]'(by decide), liftSeeds29[12]'(by decide), liftSeeds1[18]'(by decide), liftSeeds2[14]'(by decide), liftSeeds3[2]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[20]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds5[2]'(by decide), liftSeeds4[19]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[20]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[7]'(by decide), liftSeeds6[16]'(by decide), liftSeeds7[1]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide), liftSeeds9[7]'(by decide), liftSeeds27[16]'(by decide)]
theorem checked1024 : row1024.checked bank1024 = true := by decide +kernel

def row1025 : ShortRow := ⟨35568964375, [7], true, [7908254082184, 7908356687040, 7924462814592, 7906720908336], [519], [(128, 0), (129, 1), (130, 2), (131, 3), (132, 4), (133, 5), (134, 6), (144, 7), (145, 7), (146, 7), (147, 7), (148, 7), (149, 7), (150, 7), (160, 8), (161, 9), (162, 10), (163, 9), (164, 11), (165, 9), (166, 10)]⟩
def bank1025 : Array TriangleSevenLiftSeed := #[liftSeeds32[5]'(by decide), liftSeeds7[1]'(by decide), liftSeeds7[16]'(by decide), liftSeeds7[25]'(by decide), liftSeeds7[29]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds0[7]'(by decide), liftSeeds8[21]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide)]
theorem checked1025 : row1025.checked bank1025 = true := by decide +kernel

def row1026 : ShortRow := ⟨35568968215, [3], true, [7906710340105, 7906710340618, 7906711077912, 7908254082184, 7633042572576, 7906846737504, 8053311833348], [], [(8, 0), (12, 1), (40, 2), (44, 3), (72, 4), (76, 5), (264, 6), (328, 6)]⟩
def bank1026 : Array TriangleSevenLiftSeed := #[liftSeeds16[30]'(by decide), liftSeeds1[18]'(by decide), liftSeeds5[2]'(by decide), liftSeeds4[19]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked1026 : row1026.checked bank1026 = true := by decide +kernel

def row1027 : ShortRow := ⟨35569025591, [3, 4, 5, 7, 8], false, [4994226144001, 7906643493922, 7906711077912, 7908356687040, 8053311833348, 7906643493409, 7906710340618, 7908289840272, 7906846737504, 7906710340105, 7193249400066, 7924462814592, 7906720908336], [519], [(12, 0), (17, 1), (18, 2), (19, 3), (20, 4), (21, 5), (22, 6), (36, 7), (40, 8), (44, 9), (72, 10), (76, 11), (80, 12), (81, 13), (82, 14), (83, 13), (84, 11), (85, 13), (86, 11), (129, 15), (130, 16), (131, 17), (132, 18), (133, 19), (134, 20), (136, 21), (140, 21), (160, 22), (164, 22), (168, 21), (172, 21), (264, 23), (272, 24), (288, 25), (296, 23), (320, 26), (328, 23), (336, 24)]⟩
def bank1027 : Array TriangleSevenLiftSeed := #[liftSeeds1[20]'(by decide), liftSeeds2[11]'(by decide), liftSeeds2[30]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[21]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds4[21]'(by decide), liftSeeds22[9]'(by decide), liftSeeds31[29]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide), liftSeeds6[2]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[16]'(by decide), liftSeeds6[26]'(by decide), liftSeeds7[11]'(by decide), liftSeeds7[25]'(by decide), liftSeeds7[30]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds32[13]'(by decide), liftSeeds8[13]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds0[10]'(by decide), liftSeeds9[24]'(by decide)]
theorem checked1027 : row1027.checked bank1027 = true := by decide +kernel

def row1028 : ShortRow := ⟨35569025815, [7], true, [7908289840272, 7908356687040, 7924462814592, 7906643493409, 7906710340618, 7906643493922, 7906710340105], [519], [(128, 0), (129, 0), (130, 0), (131, 1), (132, 0), (133, 2), (134, 3), (136, 4), (140, 4), (160, 5), (164, 5), (168, 4), (172, 4)]⟩
def bank1028 : Array TriangleSevenLiftSeed := #[liftSeeds6[21]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds32[13]'(by decide), liftSeeds8[15]'(by decide)]
theorem checked1028 : row1028.checked bank1028 = true := by decide +kernel

def row1029 : ShortRow := ⟨35569025823, [7], true, [7908289839760, 7908356686528, 7924462814080, 7906643493409, 7906710340618, 7906643493922, 7906710340105], [519], [(128, 0), (129, 0), (130, 0), (131, 1), (132, 0), (133, 2), (134, 3), (136, 4), (140, 4), (160, 5), (164, 5), (168, 4), (172, 4)]⟩
def bank1029 : Array TriangleSevenLiftSeed := #[liftSeeds6[21]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds32[13]'(by decide), liftSeeds8[15]'(by decide)]
theorem checked1029 : row1029.checked bank1029 = true := by decide +kernel

def row1030 : ShortRow := ⟨35569025847, [3], true, [7339850892552, 7906710340105, 7906710340618, 7906711077912, 7906846737504, 7908356687040], [], [(8, 0), (12, 0), (40, 0), (44, 1), (72, 2), (76, 3), (136, 4), (140, 4), (168, 4), (172, 4)]⟩
def bank1030 : Array TriangleSevenLiftSeed := #[liftSeeds16[31]'(by decide), liftSeeds31[29]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide), liftSeeds32[13]'(by decide)]
theorem checked1030 : row1030.checked bank1030 = true := by decide +kernel

def row1031 : ShortRow := ⟨44158700047, [4], true, [5287428391696, 5304541151824, 7889608147600, 7906711077400, 7906720907824], [519], [(16, 0), (17, 0), (18, 1), (19, 1), (20, 2), (21, 2), (22, 1)]⟩
def bank1031 : Array TriangleSevenLiftSeed := #[liftSeeds2[7]'(by decide), liftSeeds2[31]'(by decide), liftSeeds19[18]'(by decide)]
theorem checked1031 : row1031.checked bank1031 = true := by decide +kernel

def row1032 : ShortRow := ⟨44158700055, [7], true, [7889608148112, 7908356687040, 7924462814592, 7906710340105, 7906710340618], [519], [(128, 0), (129, 1), (130, 2), (131, 3), (132, 4), (133, 5), (134, 6), (136, 7), (140, 7), (160, 8), (161, 9), (162, 10), (163, 9), (164, 8), (165, 9), (166, 10), (168, 7), (172, 7)]⟩
def bank1032 : Array TriangleSevenLiftSeed := #[liftSeeds6[24]'(by decide), liftSeeds6[29]'(by decide), liftSeeds7[13]'(by decide), liftSeeds7[25]'(by decide), liftSeeds7[27]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds32[13]'(by decide), liftSeeds25[10]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked1032 : row1032.checked bank1032 = true := by decide +kernel

def row1033 : ShortRow := ⟨44158700183, [7], true, [7889608025224, 7889608148112, 7908356687040, 7924462814592], [519], [(128, 0), (129, 1), (130, 2), (131, 3), (132, 4), (133, 5), (134, 6), (160, 7), (161, 8), (162, 9), (163, 8), (164, 7), (165, 8), (166, 9)]⟩
def bank1033 : Array TriangleSevenLiftSeed := #[liftSeeds6[24]'(by decide), liftSeeds6[29]'(by decide), liftSeeds7[13]'(by decide), liftSeeds7[25]'(by decide), liftSeeds7[27]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds25[10]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked1033 : row1033.checked bank1033 = true := by decide +kernel

def row1034 : ShortRow := ⟨44158701079, [4], true, [4996373594704, 4996440441616, 7889608148112, 7906711077912, 7906720908336], [519], [(16, 0), (17, 1), (18, 2), (19, 3), (20, 4), (21, 5), (22, 6)]⟩
def bank1034 : Array TriangleSevenLiftSeed := #[liftSeeds18[28]'(by decide), liftSeeds2[13]'(by decide), liftSeeds19[14]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[16]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide)]
theorem checked1034 : row1034.checked bank1034 = true := by decide +kernel

def row1035 : ShortRow := ⟨44158702103, [0, 1, 4, 6, 8], false, [4994226144001, 7503564407888, 7906710340618, 7889608148112, 7906846737504, 8053311833348, 7906710340105, 7906720908336, 7908356687040, 7924462814592, 8036199072836, 7486451647760, 4994292990529, 7906711077912], [519], [(3, 0), (5, 1), (6, 2), (17, 3), (18, 4), (19, 5), (20, 6), (21, 7), (22, 8), (33, 9), (34, 10), (35, 9), (37, 9), (38, 10), (66, 11), (72, 12), (129, 13), (130, 14), (131, 15), (133, 16), (134, 17), (161, 9), (162, 10), (163, 9), (165, 9), (166, 10), (258, 18), (264, 19), (288, 20), (290, 10), (296, 19), (320, 21), (322, 18), (328, 19)]⟩
def bank1035 : Array TriangleSevenLiftSeed := #[liftSeeds13[15]'(by decide), liftSeeds15[23]'(by decide), liftSeeds16[25]'(by decide), liftSeeds2[14]'(by decide), liftSeeds19[15]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[27]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds5[20]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[30]'(by decide), liftSeeds7[14]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds9[7]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide), liftSeeds28[12]'(by decide)]
theorem checked1035 : row1035.checked bank1035 = true := by decide +kernel

def row1036 : ShortRow := ⟨44158702111, [3], true, [7906710340105, 7906710340618, 7906711077400, 7906846736992, 7924462814080, 8036199072324, 8053311832836, 7908356686528], [], [(8, 0), (12, 1), (40, 0), (44, 2), (72, 3), (136, 4), (140, 4), (168, 4), (172, 4), (264, 5), (296, 5), (328, 5)]⟩
def bank1036 : Array TriangleSevenLiftSeed := #[liftSeeds17[27]'(by decide), liftSeeds1[16]'(by decide), liftSeeds31[29]'(by decide), liftSeeds0[5]'(by decide), liftSeeds32[13]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked1036 : row1036.checked bank1036 = true := by decide +kernel

def row1037 : ShortRow := ⟨44158704143, [4], true, [5287428391696, 5304541151824, 7889608147600, 7906711077400, 7906720907824], [519], [(16, 0), (17, 1), (18, 2), (19, 2), (20, 3), (21, 3), (22, 2)]⟩
def bank1037 : Array TriangleSevenLiftSeed := #[liftSeeds2[7]'(by decide), liftSeeds19[5]'(by decide), liftSeeds2[31]'(by decide), liftSeeds19[18]'(by decide)]
theorem checked1037 : row1037.checked bank1037 = true := by decide +kernel

def row1038 : ShortRow := ⟨44158704151, [4], true, [7486451647760, 7503564407888, 7889608148112, 7906711077912, 7906720908336], [519], [(16, 0), (17, 1), (18, 2), (19, 3), (20, 4), (21, 5), (22, 6)]⟩
def bank1038 : Array TriangleSevenLiftSeed := #[liftSeeds18[29]'(by decide), liftSeeds2[14]'(by decide), liftSeeds19[15]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[16]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide)]
theorem checked1038 : row1038.checked bank1038 = true := by decide +kernel

def row1039 : ShortRow := ⟨44158706199, [0], true, [4994226144001, 4994292990529, 7906708374033, 7906710340105], [519], [(1, 0), (3, 0), (5, 0), (33, 1), (35, 1), (37, 1), (129, 0), (131, 2), (133, 3), (161, 1), (163, 1), (165, 1)]⟩
def bank1039 : Array TriangleSevenLiftSeed := #[liftSeeds0[28]'(by decide), liftSeeds0[1]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide)]
theorem checked1039 : row1039.checked bank1039 = true := by decide +kernel

def row1040 : ShortRow := ⟨44158706207, [0], true, [4994226144001, 4994292990529, 7906708374033, 7906710340105], [519], [(1, 0), (3, 0), (5, 0), (33, 1), (35, 1), (37, 1), (129, 0), (131, 2), (133, 3), (161, 1), (163, 1), (165, 1)]⟩
def bank1040 : Array TriangleSevenLiftSeed := #[liftSeeds0[28]'(by decide), liftSeeds0[1]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide)]
theorem checked1040 : row1040.checked bank1040 = true := by decide +kernel

def row1041 : ShortRow := ⟨44158706231, [0], true, [4994226144001, 4994292990529, 7906708374033, 7906710340105], [519], [(1, 0), (3, 0), (5, 0), (33, 1), (35, 1), (37, 1), (129, 0), (131, 2), (133, 3), (161, 1), (163, 1), (165, 1)]⟩
def bank1041 : Array TriangleSevenLiftSeed := #[liftSeeds0[28]'(by decide), liftSeeds0[1]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide)]
theorem checked1041 : row1041.checked bank1041 = true := by decide +kernel

def row1042 : ShortRow := ⟨44158706327, [3], true, [7889608025224, 7906710340105, 7906710340618, 7906711077912, 7906720785448, 7906842682440, 8053311833348], [], [(8, 0), (12, 1), (264, 2)]⟩
def bank1042 : Array TriangleSevenLiftSeed := #[liftSeeds17[28]'(by decide), liftSeeds1[13]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked1042 : row1042.checked bank1042 = true := by decide +kernel

def row1043 : ShortRow := ⟨44158708247, [4], true, [7889608148112, 7906708374033, 7906708374546, 7906711077912, 7906720908336, 7906844771408, 8053311833348], [], [(16, 0), (20, 1), (272, 2)]⟩
def bank1043 : Array TriangleSevenLiftSeed := #[liftSeeds18[30]'(by decide), liftSeeds3[16]'(by decide), liftSeeds32[30]'(by decide)]
theorem checked1043 : row1043.checked bank1043 = true := by decide +kernel

def row1044 : ShortRow := ⟨44158829087, [2, 3, 4, 5, 6, 8], false, [4994226144001, 5837175816770, 7889608147600, 7633042572064, 7906710340105, 8036199072324, 7906710340618, 7906720907824, 8053311832836, 7908356686528, 7906711077400, 4994292990529, 5854288577282, 7906846736992, 7924462814080], [519], [(5, 0), (6, 1), (12, 2), (17, 3), (18, 4), (19, 5), (20, 6), (21, 7), (22, 8), (33, 9), (34, 10), (35, 9), (36, 11), (37, 9), (38, 10), (40, 12), (44, 13), (72, 14), (80, 15), (132, 16), (133, 17), (134, 18), (136, 19), (140, 19), (160, 20), (161, 9), (162, 10), (163, 9), (164, 20), (165, 9), (166, 10), (168, 19), (172, 19), (264, 21), (272, 22), (320, 23), (328, 21), (336, 22)]⟩
def bank1044 : Array TriangleSevenLiftSeed := #[liftSeeds14[11]'(by decide), liftSeeds16[9]'(by decide), liftSeeds1[19]'(by decide), liftSeeds2[17]'(by decide), liftSeeds3[2]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[20]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds21[30]'(by decide), liftSeeds5[2]'(by decide), liftSeeds31[29]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[9]'(by decide), liftSeeds8[5]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds32[13]'(by decide), liftSeeds8[21]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds28[11]'(by decide)]
theorem checked1044 : row1044.checked bank1044 = true := by decide +kernel

def row1045 : ShortRow := ⟨44158829111, [3, 4, 5, 6, 7, 8], false, [4994226144001, 7193316246594, 7889608148112, 7633042572576, 7906710340105, 8036199072836, 7906710340618, 7906720908336, 8053311833348, 7908356687040, 7906711077912, 4994292990529, 7193249400066, 7906846737504, 7924462814592], [519], [(12, 0), (17, 1), (18, 2), (19, 3), (20, 4), (21, 5), (22, 6), (33, 7), (34, 8), (35, 7), (36, 9), (37, 7), (38, 8), (40, 10), (44, 11), (72, 12), (80, 13), (129, 14), (130, 15), (131, 16), (132, 17), (133, 18), (134, 19), (136, 20), (140, 20), (160, 21), (161, 7), (162, 8), (163, 7), (164, 21), (165, 7), (166, 8), (168, 20), (172, 20), (264, 22), (272, 23), (320, 24), (328, 22), (336, 23)]⟩
def bank1045 : Array TriangleSevenLiftSeed := #[liftSeeds1[19]'(by decide), liftSeeds2[17]'(by decide), liftSeeds3[2]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[20]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds21[30]'(by decide), liftSeeds5[2]'(by decide), liftSeeds31[29]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[2]'(by decide), liftSeeds7[1]'(by decide), liftSeeds7[16]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[5]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds32[13]'(by decide), liftSeeds8[21]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds9[24]'(by decide)]
theorem checked1045 : row1045.checked bank1045 = true := by decide +kernel

def row1046 : ShortRow := ⟨44158829207, [0], true, [4994226144001, 4994292990529, 7906710340105, 7889608148112, 7906720908336], [519], [(1, 0), (3, 0), (5, 0), (17, 1), (19, 2), (21, 3), (33, 4), (35, 4), (37, 4), (129, 5), (131, 6), (133, 7), (161, 4), (163, 4), (165, 4)]⟩
def bank1046 : Array TriangleSevenLiftSeed := #[liftSeeds0[27]'(by decide), liftSeeds2[17]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds7[1]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide)]
theorem checked1046 : row1046.checked bank1046 = true := by decide +kernel

def row1047 : ShortRow := ⟨44158831127, [4], true, [7889608148112, 7906711077912, 7906720908336, 4994226144001, 8036199072836, 4994292990529, 8053311833348], [519], [(16, 0), (17, 0), (18, 0), (19, 1), (20, 0), (21, 2), (22, 3), (80, 0), (82, 4), (272, 5), (274, 5), (336, 5), (338, 5)]⟩
def bank1047 : Array TriangleSevenLiftSeed := #[liftSeeds1[29]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[16]'(by decide), liftSeeds32[30]'(by decide)]
theorem checked1047 : row1047.checked bank1047 = true := by decide +kernel

def row1048 : ShortRow := ⟨44158831255, [4], true, [7889608148112, 7906711077912, 7906720908336, 4994226144001, 8036199072836, 4994292990529, 8053311833348], [519], [(16, 0), (17, 0), (18, 0), (19, 1), (20, 0), (21, 2), (22, 3), (80, 0), (82, 4), (272, 5), (274, 5), (336, 5), (338, 5)]⟩
def bank1048 : Array TriangleSevenLiftSeed := #[liftSeeds1[29]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[16]'(by decide), liftSeeds32[30]'(by decide)]
theorem checked1048 : row1048.checked bank1048 = true := by decide +kernel

def row1049 : ShortRow := ⟨44158833175, [0, 3, 4, 6, 8], false, [4994226144001, 7503564407888, 7906710340618, 7633042572576, 7889608148112, 7908356687040, 7906710340105, 8036199072836, 7906720908336, 8053311833348, 7906846737504, 7486451647760, 7924462814592, 4994292990529, 7906711077912], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (18, 4), (19, 5), (20, 6), (21, 7), (22, 8), (33, 9), (35, 9), (37, 9), (40, 10), (44, 11), (66, 12), (72, 13), (129, 14), (131, 15), (133, 16), (136, 17), (140, 17), (161, 9), (163, 9), (165, 9), (168, 17), (172, 17), (258, 18), (264, 19), (320, 20), (322, 18), (328, 19)]⟩
def bank1049 : Array TriangleSevenLiftSeed := #[liftSeeds13[15]'(by decide), liftSeeds15[23]'(by decide), liftSeeds1[16]'(by decide), liftSeeds2[14]'(by decide), liftSeeds3[2]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[20]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds5[2]'(by decide), liftSeeds31[29]'(by decide), liftSeeds5[20]'(by decide), liftSeeds0[5]'(by decide), liftSeeds7[1]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds9[7]'(by decide), liftSeeds33[19]'(by decide), liftSeeds27[16]'(by decide)]
theorem checked1049 : row1049.checked bank1049 = true := by decide +kernel

def row1050 : ShortRow := ⟨44158837271, [0], true, [4994226144001, 4994292990529, 7906708374033, 7906710340105], [519], [(1, 0), (3, 0), (5, 0), (33, 1), (35, 1), (37, 1), (129, 2), (131, 3), (133, 4), (161, 1), (163, 1), (165, 1)]⟩
def bank1050 : Array TriangleSevenLiftSeed := #[liftSeeds0[28]'(by decide), liftSeeds0[1]'(by decide), liftSeeds7[1]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide)]
theorem checked1050 : row1050.checked bank1050 = true := by decide +kernel

def row1051 : ShortRow := ⟨44162892311, [4], true, [7889608148112, 7906711077912, 7906720908336, 4994226144001, 8036199072836, 4994292990529, 8053311833348], [519], [(16, 0), (17, 0), (18, 0), (19, 1), (20, 0), (21, 2), (22, 3), (80, 0), (82, 4), (272, 5), (274, 5), (336, 5), (338, 5)]⟩
def bank1051 : Array TriangleSevenLiftSeed := #[liftSeeds2[8]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[16]'(by decide), liftSeeds32[30]'(by decide)]
theorem checked1051 : row1051.checked bank1051 = true := by decide +kernel

def row1052 : ShortRow := ⟨44162894359, [4], true, [7889608148112, 7906711077912, 7906720908336, 4994226144001, 8036199072836, 4994292990529, 8053311833348], [519], [(16, 0), (17, 1), (18, 0), (19, 2), (20, 3), (21, 4), (22, 5), (80, 6), (82, 7), (272, 8), (274, 8), (336, 8), (338, 8)]⟩
def bank1052 : Array TriangleSevenLiftSeed := #[liftSeeds2[8]'(by decide), liftSeeds2[13]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[16]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[6]'(by decide), liftSeeds6[16]'(by decide), liftSeeds32[30]'(by decide)]
theorem checked1052 : row1052.checked bank1052 = true := by decide +kernel

def row1053 : ShortRow := ⟨44163023383, [4], true, [7889608148112, 7906711077912, 7906720908336, 4994226144001, 8036199072836, 4994292990529, 8053311833348], [519], [(16, 0), (17, 1), (18, 2), (19, 3), (20, 4), (21, 5), (22, 6), (80, 7), (82, 8), (272, 9), (274, 9), (336, 9), (338, 9)]⟩
def bank1053 : Array TriangleSevenLiftSeed := #[liftSeeds2[8]'(by decide), liftSeeds2[17]'(by decide), liftSeeds3[2]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[20]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[9]'(by decide), liftSeeds6[16]'(by decide), liftSeeds32[30]'(by decide)]
theorem checked1053 : row1053.checked bank1053 = true := by decide +kernel

def row1054 : ShortRow := ⟨44163025431, [4], true, [7889608148112, 7906711077912, 7906720908336, 4994226144001, 8036199072836, 4994292990529, 8053311833348], [519], [(16, 0), (17, 0), (18, 0), (19, 1), (20, 0), (21, 2), (22, 3), (80, 0), (82, 4), (272, 5), (274, 5), (336, 5), (338, 5)]⟩
def bank1054 : Array TriangleSevenLiftSeed := #[liftSeeds1[29]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[16]'(by decide), liftSeeds32[30]'(by decide)]
theorem checked1054 : row1054.checked bank1054 = true := by decide +kernel

def row1055 : ShortRow := ⟨44192252439, [0, 3, 4, 6, 8], false, [4995295691521, 7889608148112, 7905641530440, 7906710340618, 7906846737504, 8053311833348, 7906720908336, 4995362538049, 7906710340105, 7924462814592, 8036199072836, 7906711077912, 7923393266976, 7908356687040], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (18, 4), (19, 5), (20, 6), (21, 7), (22, 8), (33, 9), (35, 9), (37, 9), (40, 10), (44, 11), (66, 12), (80, 13), (82, 14), (129, 15), (131, 16), (133, 17), (136, 18), (140, 18), (161, 9), (163, 9), (165, 9), (168, 18), (172, 18), (258, 19), (264, 20), (272, 21), (274, 21), (320, 22), (322, 22), (336, 21), (338, 21)]⟩
def bank1055 : Array TriangleSevenLiftSeed := #[liftSeeds13[16]'(by decide), liftSeeds15[24]'(by decide), liftSeeds1[25]'(by decide), liftSeeds2[23]'(by decide), liftSeeds3[6]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[24]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds5[5]'(by decide), liftSeeds31[29]'(by decide), liftSeeds5[24]'(by decide), liftSeeds6[14]'(by decide), liftSeeds6[16]'(by decide), liftSeeds7[5]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds9[14]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds10[3]'(by decide)]
theorem checked1055 : row1055.checked bank1055 = true := by decide +kernel

def row1056 : ShortRow := ⟨44192252447, [4], true, [7889608147600, 7906711077400, 7906720907824, 4995295691521, 5837175816770, 8036199072324, 5854288577282, 4995362538049, 8053311832836], [519], [(16, 0), (17, 0), (18, 0), (19, 1), (20, 2), (21, 3), (22, 4), (80, 0), (272, 5), (336, 5)]⟩
def bank1056 : Array TriangleSevenLiftSeed := #[liftSeeds18[31]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[24]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds32[30]'(by decide)]
theorem checked1056 : row1056.checked bank1056 = true := by decide +kernel

def row1057 : ShortRow := ⟨44192252471, [4], true, [7889608148112, 7906711077912, 7906720908336, 4995295691521, 7194385794114, 8036199072836, 7194318947586, 4995362538049, 8053311833348], [519], [(16, 0), (17, 1), (18, 2), (19, 3), (20, 4), (21, 5), (22, 6), (80, 7), (272, 8), (336, 8)]⟩
def bank1057 : Array TriangleSevenLiftSeed := #[liftSeeds19[0]'(by decide), liftSeeds2[11]'(by decide), liftSeeds2[30]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[24]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[2]'(by decide), liftSeeds32[30]'(by decide)]
theorem checked1057 : row1057.checked bank1057 = true := by decide +kernel

def row1058 : ShortRow := ⟨44225806871, [0], true, [4994226144001, 4994292990529, 7906710340105, 7889608148112, 7906720908336], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 4), (21, 5), (33, 6), (35, 6), (37, 6), (129, 7), (131, 8), (133, 9), (161, 6), (163, 6), (165, 6)]⟩
def bank1058 : Array TriangleSevenLiftSeed := #[liftSeeds0[29]'(by decide), liftSeeds1[3]'(by decide), liftSeeds1[6]'(by decide), liftSeeds2[24]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds7[6]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide)]
theorem checked1058 : row1058.checked bank1058 = true := by decide +kernel

def row1059 : ShortRow := ⟨44225806879, [3], true, [7906710340105, 7906710340618, 7906711077400, 7906846736992, 7924462814080, 8036199072324, 8053311832836, 7908356686528, 7923959497536], [], [(8, 0), (12, 1), (40, 2), (44, 3), (72, 4), (136, 5), (140, 5), (168, 5), (172, 5), (264, 6), (296, 6)]⟩
def bank1059 : Array TriangleSevenLiftSeed := #[liftSeeds17[29]'(by decide), liftSeeds1[26]'(by decide), liftSeeds5[6]'(by decide), liftSeeds31[29]'(by decide), liftSeeds0[5]'(by decide), liftSeeds32[13]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked1059 : row1059.checked bank1059 = true := by decide +kernel

def row1060 : ShortRow := ⟨44225806903, [3], true, [7906710340105, 7906710340618, 7906711077912, 7906846737504, 7924462814592, 8036199072836, 8053311833348, 7908356687040, 7923959498048], [], [(8, 0), (12, 1), (40, 2), (44, 3), (72, 4), (136, 5), (140, 5), (168, 5), (172, 5), (264, 6), (296, 6)]⟩
def bank1060 : Array TriangleSevenLiftSeed := #[liftSeeds17[30]'(by decide), liftSeeds1[26]'(by decide), liftSeeds5[6]'(by decide), liftSeeds31[29]'(by decide), liftSeeds0[5]'(by decide), liftSeeds32[13]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked1060 : row1060.checked bank1060 = true := by decide +kernel

def row1061 : ShortRow := ⟨44225808911, [8], true, [5287428391696, 5854288577282, 7923959497536, 7924462814080, 8053311832836, 7906710340105], [], [(256, 0), (257, 0), (264, 0), (288, 1), (289, 2), (296, 1)]⟩
def bank1061 : Array TriangleSevenLiftSeed := #[liftSeeds9[0]'(by decide), liftSeeds9[22]'(by decide), liftSeeds21[27]'(by decide)]
theorem checked1061 : row1061.checked bank1061 = true := by decide +kernel

def row1062 : ShortRow := ⟨44225808919, [0], true, [4994226144001, 4994292990529, 7906710340105, 7889608148112, 7906720908336], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 4), (21, 5), (33, 6), (35, 6), (37, 6), (129, 7), (131, 8), (133, 9), (161, 6), (163, 6), (165, 6)]⟩
def bank1062 : Array TriangleSevenLiftSeed := #[liftSeeds0[22]'(by decide), liftSeeds1[3]'(by decide), liftSeeds1[6]'(by decide), liftSeeds2[13]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds6[29]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide)]
theorem checked1062 : row1062.checked bank1062 = true := by decide +kernel

def row1063 : ShortRow := ⟨44225809943, [8], true, [4994226144001, 4996440441616, 7923959498048, 7924462814592, 8053311833348, 7906710340618], [], [(256, 0), (258, 1), (264, 2), (288, 3), (290, 4), (296, 2)]⟩
def bank1063 : Array TriangleSevenLiftSeed := #[liftSeeds25[27]'(by decide), liftSeeds9[6]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked1063 : row1063.checked bank1063 = true := by decide +kernel

def row1064 : ShortRow := ⟨44225810967, [8], true, [4994226144001, 7486451647760, 7923959498048, 7924462814592, 8053311833348, 7906710340618], [], [(256, 0), (258, 1), (264, 2), (288, 3), (290, 4), (296, 2)]⟩
def bank1064 : Array TriangleSevenLiftSeed := #[liftSeeds26[15]'(by decide), liftSeeds9[7]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked1064 : row1064.checked bank1064 = true := by decide +kernel

def row1065 : ShortRow := ⟨44225813007, [8], true, [5287428391696, 5854288577282, 7923959497536, 7924462814080, 8053311832836, 7906710340105], [], [(256, 0), (257, 0), (264, 0), (288, 1), (289, 2), (296, 1)]⟩
def bank1065 : Array TriangleSevenLiftSeed := #[liftSeeds9[0]'(by decide), liftSeeds9[22]'(by decide), liftSeeds21[27]'(by decide)]
theorem checked1065 : row1065.checked bank1065 = true := by decide +kernel

def row1066 : ShortRow := ⟨44225813015, [8], true, [4994226144001, 7486451647760, 7923959498048, 7924462814592, 8053311833348, 7906710340618], [], [(256, 0), (258, 1), (264, 2), (288, 3), (290, 4), (296, 2)]⟩
def bank1066 : Array TriangleSevenLiftSeed := #[liftSeeds25[29]'(by decide), liftSeeds9[6]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked1066 : row1066.checked bank1066 = true := by decide +kernel

def row1067 : ShortRow := ⟨44230001175, [8], true, [4994226144001, 7922248516872, 7923959498048, 7924462814592, 8053311833348, 7906720908336], [], [(256, 0), (258, 1), (272, 2), (274, 2), (288, 3), (290, 4)]⟩
def bank1067 : Array TriangleSevenLiftSeed := #[liftSeeds26[16]'(by decide), liftSeeds9[15]'(by decide), liftSeeds32[30]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked1067 : row1067.checked bank1067 = true := by decide +kernel

def row1068 : ShortRow := ⟨44230003223, [8], true, [4994226144001, 7922248516872, 7923959498048, 7924462814592, 8053311833348, 7906720908336], [], [(256, 0), (258, 1), (272, 2), (274, 2), (288, 3), (290, 4)]⟩
def bank1068 : Array TriangleSevenLiftSeed := #[liftSeeds26[16]'(by decide), liftSeeds9[6]'(by decide), liftSeeds32[30]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked1068 : row1068.checked bank1068 = true := by decide +kernel

def row1069 : ShortRow := ⟨44230007319, [8], true, [4994226144001, 7486451647760, 7922248516872, 7923959498048, 7924462814592, 8053311833348], [], [(256, 0), (258, 1), (288, 2), (290, 3)]⟩
def bank1069 : Array TriangleSevenLiftSeed := #[liftSeeds25[29]'(by decide), liftSeeds9[6]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked1069 : row1069.checked bank1069 = true := by decide +kernel

def row1070 : ShortRow := ⟨44259361303, [3], true, [7905641530440, 7906710340105, 7906710340618, 7906711077912, 7923393266976, 7924462814592, 8053311833348], [], [(8, 0), (12, 1), (40, 2), (44, 3), (136, 4), (140, 4), (168, 4), (172, 4), (264, 5)]⟩
def bank1070 : Array TriangleSevenLiftSeed := #[liftSeeds17[31]'(by decide), liftSeeds1[26]'(by decide), liftSeeds5[6]'(by decide), liftSeeds31[29]'(by decide), liftSeeds32[13]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked1070 : row1070.checked bank1070 = true := by decide +kernel

def row1071 : ShortRow := ⟨44259361311, [4], true, [7889608147600, 7906217591376, 7906711077400, 7906720907824, 4995295691521, 5854288577282, 8053311832836], [519], [(16, 0), (17, 1), (18, 0), (19, 2), (20, 3), (21, 4), (22, 5), (272, 6)]⟩
def bank1071 : Array TriangleSevenLiftSeed := #[liftSeeds18[31]'(by decide), liftSeeds2[24]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[24]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds32[30]'(by decide)]
theorem checked1071 : row1071.checked bank1071 = true := by decide +kernel

def row1072 : ShortRow := ⟨44259361335, [4], true, [7889608148112, 7906217591888, 7906711077912, 7906720908336, 4995295691521, 7194318947586, 8053311833348], [519], [(16, 0), (17, 1), (18, 2), (19, 3), (20, 4), (21, 5), (22, 6), (272, 7)]⟩
def bank1072 : Array TriangleSevenLiftSeed := #[liftSeeds19[0]'(by decide), liftSeeds2[24]'(by decide), liftSeeds2[30]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[24]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds32[30]'(by decide)]
theorem checked1072 : row1072.checked bank1072 = true := by decide +kernel

def row1073 : ShortRow := ⟨44695568935, [3, 4, 6, 7, 8], false, [5707687084553, 7193249400066, 7193253455040, 7195361092656, 8008720524300, 7193249399553, 7193316246594, 7195427939472, 7193347826784, 7193249523072, 7235626411032, 7193316246081, 7906710340618], [519], [(17, 0), (18, 1), (19, 0), (20, 2), (21, 0), (22, 1), (40, 3), (68, 4), (72, 5), (80, 6), (84, 6), (129, 7), (130, 8), (131, 8), (132, 9), (133, 7), (134, 8), (136, 10), (160, 11), (161, 11), (162, 11), (163, 11), (164, 11), (165, 11), (166, 11), (168, 11), (260, 12), (264, 13), (272, 14), (276, 14), (288, 15), (292, 16), (296, 3), (320, 17), (324, 18), (328, 13), (336, 6), (340, 6)]⟩
def bank1073 : Array TriangleSevenLiftSeed := #[liftSeeds2[25]'(by decide), liftSeeds3[9]'(by decide), liftSeeds19[28]'(by decide), liftSeeds5[7]'(by decide), liftSeeds23[16]'(by decide), liftSeeds6[1]'(by decide), liftSeeds6[12]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds25[7]'(by decide), liftSeeds32[16]'(by decide), liftSeeds25[11]'(by decide), liftSeeds27[12]'(by decide), liftSeeds33[20]'(by decide), liftSeeds33[2]'(by decide), liftSeeds9[23]'(by decide), liftSeeds21[29]'(by decide), liftSeeds28[13]'(by decide), liftSeeds33[5]'(by decide)]
theorem checked1073 : row1073.checked bank1073 = true := by decide +kernel

def row1074 : ShortRow := ⟨44695568943, [0, 1, 4, 6, 7], false, [5690584892048, 5707687084553, 5707823481440, 5854288577282, 8036199072324, 5707697652272, 5725439558528, 7906710340618, 7193249399553, 5707687821848, 5837175816770, 5709333430976, 7193316246081, 8008720524300, 8053311832836], [519], [(3, 0), (5, 1), (6, 2), (17, 3), (18, 4), (19, 3), (20, 5), (21, 3), (22, 4), (33, 6), (34, 7), (35, 6), (37, 6), (38, 7), (72, 8), (80, 9), (129, 10), (130, 11), (131, 11), (132, 12), (133, 12), (134, 12), (136, 13), (160, 14), (161, 6), (162, 14), (163, 6), (164, 14), (165, 6), (166, 14), (168, 14), (272, 15), (320, 16), (328, 17), (336, 9)]⟩
def bank1074 : Array TriangleSevenLiftSeed := #[liftSeeds13[17]'(by decide), liftSeeds15[25]'(by decide), liftSeeds30[4]'(by decide), liftSeeds2[25]'(by decide), liftSeeds3[8]'(by decide), liftSeeds3[26]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds6[0]'(by decide), liftSeeds6[12]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds8[2]'(by decide), liftSeeds32[17]'(by decide), liftSeeds25[11]'(by decide), liftSeeds33[1]'(by decide), liftSeeds27[18]'(by decide), liftSeeds33[20]'(by decide)]
theorem checked1074 : row1074.checked bank1074 = true := by decide +kernel

def row1075 : ShortRow := ⟨44695568951, [0, 3, 4, 6, 7], false, [4994226144001, 7193316246594, 7889608148112, 8008720524300, 7906720908336, 7906846737504, 7906710340618, 7924462814592, 4994292990529, 5707687084553, 8036199072836, 7906711077912, 7193249400066, 7908356687040, 8053311833348], [519], [(3, 0), (5, 1), (17, 2), (18, 3), (19, 2), (20, 4), (21, 2), (22, 5), (33, 6), (35, 6), (37, 6), (40, 7), (72, 8), (80, 9), (129, 10), (130, 11), (131, 12), (132, 13), (133, 14), (134, 11), (136, 15), (160, 16), (161, 6), (162, 17), (163, 6), (164, 16), (165, 6), (166, 17), (168, 16), (264, 18), (272, 19), (296, 18), (320, 20), (328, 18), (336, 19)]⟩
def bank1075 : Array TriangleSevenLiftSeed := #[liftSeeds29[8]'(by decide), liftSeeds29[23]'(by decide), liftSeeds2[25]'(by decide), liftSeeds3[9]'(by decide), liftSeeds19[20]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds5[7]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[12]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds7[25]'(by decide), liftSeeds25[4]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds25[11]'(by decide), liftSeeds21[28]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds9[24]'(by decide)]
theorem checked1075 : row1075.checked bank1075 = true := by decide +kernel

def row1076 : ShortRow := ⟨44695568975, [1], true, [5837175816770, 5854288577282, 7906710340618, 5690584892048, 5707697652272], [519], [(2, 0), (3, 1), (6, 2), (18, 3), (19, 3), (22, 3), (34, 4), (35, 5), (38, 4), (130, 6), (131, 6), (134, 7), (162, 4), (163, 5), (166, 4)]⟩
def bank1076 : Array TriangleSevenLiftSeed := #[liftSeeds11[14]'(by decide), liftSeeds12[26]'(by decide), liftSeeds16[18]'(by decide), liftSeeds3[8]'(by decide), liftSeeds4[13]'(by decide), liftSeeds21[27]'(by decide), liftSeeds7[20]'(by decide), liftSeeds8[2]'(by decide)]
theorem checked1076 : row1076.checked bank1076 = true := by decide +kernel

def row1077 : ShortRow := ⟨44695569191, [0], true, [5707687084553, 7193249399553, 7193316246081, 7195361092656, 7195427939472], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 3), (21, 3), (33, 4), (35, 4), (37, 5), (129, 6), (131, 7), (133, 6), (161, 8), (163, 8), (165, 8)]⟩
def bank1077 : Array TriangleSevenLiftSeed := #[liftSeeds10[25]'(by decide), liftSeeds12[27]'(by decide), liftSeeds15[3]'(by decide), liftSeeds2[25]'(by decide), liftSeeds4[12]'(by decide), liftSeeds21[29]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked1077 : row1077.checked bank1077 = true := by decide +kernel

def row1078 : ShortRow := ⟨44695569935, [7], true, [5690584892048, 5709333430976, 5725439558528, 5707687084553, 7906710340618, 8008720524300], [519], [(128, 0), (129, 0), (130, 1), (131, 1), (132, 2), (133, 2), (134, 2), (136, 3), (160, 0), (161, 4), (162, 5), (163, 4), (164, 2), (165, 4), (166, 5), (168, 3)]⟩
def bank1078 : Array TriangleSevenLiftSeed := #[liftSeeds24[11]'(by decide), liftSeeds7[20]'(by decide), liftSeeds8[2]'(by decide), liftSeeds32[17]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide)]
theorem checked1078 : row1078.checked bank1078 = true := by decide +kernel

def row1079 : ShortRow := ⟨44695569959, [3], true, [5707687084553, 5707819303496, 7235626411032, 7906710340618, 8008720524300, 7193249523072], [], [(8, 0), (40, 1), (136, 2), (168, 3), (264, 4), (296, 1)]⟩
def bank1079 : Array TriangleSevenLiftSeed := #[liftSeeds18[0]'(by decide), liftSeeds5[7]'(by decide), liftSeeds32[16]'(by decide), liftSeeds25[11]'(by decide), liftSeeds33[20]'(by decide)]
theorem checked1079 : row1079.checked bank1079 = true := by decide +kernel

def row1080 : ShortRow := ⟨44695569999, [7], true, [5690584769160, 5690584892048, 5709333430976, 5725439558528], [519], [(128, 0), (129, 0), (130, 1), (131, 1), (132, 2), (133, 2), (134, 2), (160, 0), (161, 3), (162, 4), (163, 3), (164, 2), (165, 3), (166, 4)]⟩
def bank1080 : Array TriangleSevenLiftSeed := #[liftSeeds24[11]'(by decide), liftSeeds7[20]'(by decide), liftSeeds8[2]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide)]
theorem checked1080 : row1080.checked bank1080 = true := by decide +kernel

def row1081 : ShortRow := ⟨44695573007, [3], true, [5707687084553, 5707687821848, 7467151991880, 7906710340618, 8008720524300, 5725439558528], [], [(8, 0), (40, 1), (136, 2), (168, 2), (264, 3), (296, 4)]⟩
def bank1081 : Array TriangleSevenLiftSeed := #[liftSeeds18[1]'(by decide), liftSeeds22[13]'(by decide), liftSeeds32[17]'(by decide), liftSeeds9[18]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked1081 : row1081.checked bank1081 = true := by decide +kernel

def row1082 : ShortRow := ⟨44695573015, [3], true, [5707687084553, 7467151991880, 7906710340618, 7906711077912, 8008720524300, 7924462814592], [], [(8, 0), (40, 1), (136, 2), (168, 2), (264, 3), (296, 3)]⟩
def bank1082 : Array TriangleSevenLiftSeed := #[liftSeeds18[2]'(by decide), liftSeeds22[14]'(by decide), liftSeeds32[13]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked1082 : row1082.checked bank1082 = true := by decide +kernel

def row1083 : ShortRow := ⟨44695573031, [7], true, [7193249523072, 7193253455040, 7195427939472, 5707687084553, 7906710340618, 8008720524300], [519], [(128, 0), (129, 1), (130, 2), (131, 2), (132, 0), (133, 1), (134, 2), (136, 3), (160, 4), (161, 4), (162, 4), (163, 4), (164, 4), (165, 4), (166, 4), (168, 4)]⟩
def bank1083 : Array TriangleSevenLiftSeed := #[liftSeeds24[12]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds32[16]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked1083 : row1083.checked bank1083 = true := by decide +kernel

def row1084 : ShortRow := ⟨44695573287, [7], true, [7193249523072, 7193253455040, 7195427939472, 7324276958344], [519], [(128, 0), (129, 1), (130, 2), (131, 2), (132, 0), (133, 1), (134, 2), (160, 3), (161, 3), (162, 3), (163, 3), (164, 3), (165, 3), (166, 3)]⟩
def bank1084 : Array TriangleSevenLiftSeed := #[liftSeeds24[12]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked1084 : row1084.checked bank1084 = true := by decide +kernel

def row1085 : ShortRow := ⟨44695574031, [3], true, [5707687084553, 5707687821848, 5707819303496, 7906710340618, 8008720524300, 5725439558528], [], [(8, 0), (40, 1), (136, 2), (168, 2), (264, 0), (296, 3)]⟩
def bank1085 : Array TriangleSevenLiftSeed := #[liftSeeds18[1]'(by decide), liftSeeds22[13]'(by decide), liftSeeds32[17]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked1085 : row1085.checked bank1085 = true := by decide +kernel

def row1086 : ShortRow := ⟨44695574039, [3], true, [5707687084553, 5707819303496, 7906710340618, 7906711077912, 8008720524300, 7924462814592], [], [(8, 0), (40, 1), (136, 2), (168, 2), (264, 3), (296, 3)]⟩
def bank1086 : Array TriangleSevenLiftSeed := #[liftSeeds18[2]'(by decide), liftSeeds22[14]'(by decide), liftSeeds32[13]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked1086 : row1086.checked bank1086 = true := by decide +kernel

def row1087 : ShortRow := ⟨44695574055, [3], true, [5707687084553, 5707819303496, 7235626411032, 7906710340618, 8008720524300, 7193249523072], [], [(8, 0), (40, 1), (136, 2), (168, 3), (264, 4), (296, 1)]⟩
def bank1087 : Array TriangleSevenLiftSeed := #[liftSeeds18[0]'(by decide), liftSeeds5[7]'(by decide), liftSeeds32[16]'(by decide), liftSeeds25[11]'(by decide), liftSeeds33[20]'(by decide)]
theorem checked1087 : row1087.checked bank1087 = true := by decide +kernel

def row1088 : ShortRow := ⟨44695577103, [1], true, [5837175816770, 5854288577282, 7906708374546, 7906710340618], [519], [(2, 0), (3, 0), (6, 1), (34, 2), (35, 3), (38, 2), (130, 4), (131, 4), (134, 5), (162, 2), (163, 3), (166, 2)]⟩
def bank1088 : Array TriangleSevenLiftSeed := #[liftSeeds11[15]'(by decide), liftSeeds16[19]'(by decide), liftSeeds4[13]'(by decide), liftSeeds21[27]'(by decide), liftSeeds7[20]'(by decide), liftSeeds8[2]'(by decide)]
theorem checked1088 : row1088.checked bank1088 = true := by decide +kernel

def row1089 : ShortRow := ⟨44695577127, [0], true, [5707685118481, 5707687084553, 7193249399553, 7193316246081], [519], [(1, 0), (3, 0), (5, 0), (33, 1), (35, 1), (37, 2), (129, 3), (131, 4), (133, 3), (161, 5), (163, 5), (165, 5)]⟩
def bank1089 : Array TriangleSevenLiftSeed := #[liftSeeds10[26]'(by decide), liftSeeds4[12]'(by decide), liftSeeds21[29]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked1089 : row1089.checked bank1089 = true := by decide +kernel

def row1090 : ShortRow := ⟨44695577135, [0], true, [5707685118481, 5707687084553, 7193249399553, 7193316246081], [519], [(1, 0), (3, 0), (5, 0), (33, 1), (35, 1), (37, 1), (129, 2), (131, 3), (133, 4), (161, 1), (163, 1), (165, 1)]⟩
def bank1090 : Array TriangleSevenLiftSeed := #[liftSeeds10[26]'(by decide), liftSeeds21[27]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds8[2]'(by decide)]
theorem checked1090 : row1090.checked bank1090 = true := by decide +kernel

def row1091 : ShortRow := ⟨44695577143, [0], true, [4994226144001, 4994292990529, 5707685118481, 5707687084553], [519], [(1, 0), (3, 0), (5, 0), (33, 1), (35, 1), (37, 1), (129, 2), (131, 3), (133, 4), (161, 1), (163, 1), (165, 1)]⟩
def bank1091 : Array TriangleSevenLiftSeed := #[liftSeeds0[28]'(by decide), liftSeeds0[1]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide)]
theorem checked1091 : row1091.checked bank1091 = true := by decide +kernel

def row1092 : ShortRow := ⟨44695577167, [3], true, [5690584769160, 5707687084553, 5707687821848, 5707697529384, 5707819426376, 7906710340618, 8008720524300], [], [(8, 0), (264, 0)]⟩
def bank1092 : Array TriangleSevenLiftSeed := #[liftSeeds30[23]'(by decide)]
theorem checked1092 : row1092.checked bank1092 = true := by decide +kernel

def row1093 : ShortRow := ⟨44695577383, [3], true, [5707687084553, 7324210111528, 7324276958344, 7338302973000, 7372528493592, 7906710340618, 8008720524300], [], [(8, 0), (264, 1)]⟩
def bank1093 : Array TriangleSevenLiftSeed := #[liftSeeds30[24]'(by decide), liftSeeds33[20]'(by decide)]
theorem checked1093 : row1093.checked bank1093 = true := by decide +kernel

def row1094 : ShortRow := ⟨44695578127, [4], true, [5690584892048, 5707685118481, 5707687821848, 5707697652272, 5707821515344, 7906708374546, 8016773587988], [], [(16, 0), (272, 1)]⟩
def bank1094 : Array TriangleSevenLiftSeed := #[liftSeeds31[7]'(by decide), liftSeeds33[1]'(by decide)]
theorem checked1094 : row1094.checked bank1094 = true := by decide +kernel

def row1095 : ShortRow := ⟨44695581223, [4], true, [5707685118481, 7195361092656, 7195427939472, 7235626411032, 7459098928208, 7906708374546, 8016773587988], [], [(16, 0), (272, 1)]⟩
def bank1095 : Array TriangleSevenLiftSeed := #[liftSeeds31[8]'(by decide), liftSeeds33[2]'(by decide)]
theorem checked1095 : row1095.checked bank1095 = true := by decide +kernel

def row1096 : ShortRow := ⟨44697666063, [4], true, [5690584892048, 5707687821848, 5707697652272, 5837175816770, 8053311832836, 5854288577282, 8036199072324], [519], [(16, 0), (17, 0), (18, 1), (19, 1), (20, 2), (21, 2), (22, 1), (80, 0), (81, 3), (272, 4), (273, 4), (336, 4), (337, 4)]⟩
def bank1096 : Array TriangleSevenLiftSeed := #[liftSeeds19[1]'(by decide), liftSeeds3[8]'(by decide), liftSeeds3[26]'(by decide), liftSeeds23[27]'(by decide), liftSeeds33[1]'(by decide)]
theorem checked1096 : row1096.checked bank1096 = true := by decide +kernel

def row1097 : ShortRow := ⟨44697667087, [8], true, [5723225260808, 5725439558528, 5854288577282, 8053311832836, 5707697652272, 5707823481440], [], [(256, 0), (257, 1), (272, 2), (273, 2), (288, 3), (289, 4), (320, 5), (321, 6), (336, 2), (337, 2)]⟩
def bank1097 : Array TriangleSevenLiftSeed := #[liftSeeds32[26]'(by decide), liftSeeds26[21]'(by decide), liftSeeds33[1]'(by decide), liftSeeds9[22]'(by decide), liftSeeds21[27]'(by decide), liftSeeds27[21]'(by decide), liftSeeds33[4]'(by decide)]
theorem checked1097 : row1097.checked bank1097 = true := by decide +kernel

def row1098 : ShortRow := ⟨44703957543, [8], true, [7193249399553, 7193249400066, 7193249523072, 7760109708552, 7193347826784, 7195361092656], [], [(256, 0), (260, 0), (272, 1), (276, 1), (288, 2), (292, 3), (320, 0), (324, 4), (336, 5), (340, 5)]⟩
def bank1098 : Array TriangleSevenLiftSeed := #[liftSeeds26[17]'(by decide), liftSeeds33[2]'(by decide), liftSeeds9[23]'(by decide), liftSeeds21[29]'(by decide), liftSeeds33[5]'(by decide), liftSeeds6[12]'(by decide)]
theorem checked1098 : row1098.checked bank1098 = true := by decide +kernel

def row1099 : ShortRow := ⟨44703961639, [8], true, [7193249399553, 7193249400066, 7193249523072, 7760109708552, 7193347826784, 7195361092656], [804], [(256, 0), (260, 1), (272, 2), (276, 2), (288, 3), (320, 4), (324, 5), (336, 6), (340, 6)]⟩
def bank1099 : Array TriangleSevenLiftSeed := #[liftSeeds26[17]'(by decide), liftSeeds27[4]'(by decide), liftSeeds33[2]'(by decide), liftSeeds9[23]'(by decide), liftSeeds27[25]'(by decide), liftSeeds33[5]'(by decide), liftSeeds6[12]'(by decide)]
theorem checked1099 : row1099.checked bank1099 = true := by decide +kernel

def row1100 : ShortRow := ⟨44729123367, [5], true, [7194319070496, 7194326934624, 7195361092656, 5707687084553, 7906710340618, 8008787371020], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 3), (38, 3), (40, 4), (160, 5), (161, 5), (162, 5), (163, 5), (164, 5), (165, 5), (166, 5), (168, 5)]⟩
def bank1100 : Array TriangleSevenLiftSeed := #[liftSeeds21[15]'(by decide), liftSeeds4[12]'(by decide), liftSeeds4[14]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked1100 : row1100.checked bank1100 = true := by decide +kernel

def row1101 : ShortRow := ⟨44729123375, [4], true, [5690584892048, 5707687821848, 5707697652272, 5837175816770, 7194318947073, 8036199072324, 5854288577282, 7194385793601, 8053311832836], [519], [(16, 0), (17, 1), (18, 2), (19, 1), (20, 3), (21, 1), (22, 2), (80, 4), (272, 5), (336, 4)]⟩
def bank1101 : Array TriangleSevenLiftSeed := #[liftSeeds31[9]'(by decide), liftSeeds2[25]'(by decide), liftSeeds3[8]'(by decide), liftSeeds3[26]'(by decide), liftSeeds6[12]'(by decide), liftSeeds33[1]'(by decide)]
theorem checked1101 : row1101.checked bank1101 = true := by decide +kernel

def row1102 : ShortRow := ⟨44729123383, [4], true, [7889608148112, 7906711077912, 7906720908336, 4995295691521, 7194385794114, 8036199072836, 7194318947586, 4995362538049, 8053311833348], [519], [(16, 0), (17, 1), (18, 2), (19, 1), (20, 3), (21, 1), (22, 4), (80, 5), (272, 6), (336, 6)]⟩
def bank1102 : Array TriangleSevenLiftSeed := #[liftSeeds19[0]'(by decide), liftSeeds2[25]'(by decide), liftSeeds3[9]'(by decide), liftSeeds19[20]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[12]'(by decide), liftSeeds32[30]'(by decide)]
theorem checked1102 : row1102.checked bank1102 = true := by decide +kernel

def row1103 : ShortRow := ⟨44762677775, [1], true, [5837175816770, 5854288577282, 7906710340618, 5690584892048, 5707697652272], [519], [(2, 0), (3, 1), (6, 2), (18, 3), (19, 3), (22, 3), (34, 4), (35, 5), (38, 4), (130, 6), (131, 6), (134, 7), (162, 4), (163, 5), (166, 4)]⟩
def bank1103 : Array TriangleSevenLiftSeed := #[liftSeeds11[16]'(by decide), liftSeeds13[9]'(by decide), liftSeeds16[21]'(by decide), liftSeeds3[8]'(by decide), liftSeeds4[13]'(by decide), liftSeeds21[27]'(by decide), liftSeeds7[20]'(by decide), liftSeeds8[2]'(by decide)]
theorem checked1103 : row1103.checked bank1103 = true := by decide +kernel

def row1104 : ShortRow := ⟨44762677799, [0], true, [5707687084553, 7193249399553, 7193316246081, 7195361092656, 7195427939472], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 3), (21, 3), (33, 4), (35, 4), (37, 5), (129, 6), (131, 7), (133, 6), (161, 8), (163, 8), (165, 8)]⟩
def bank1104 : Array TriangleSevenLiftSeed := #[liftSeeds10[27]'(by decide), liftSeeds13[10]'(by decide), liftSeeds15[16]'(by decide), liftSeeds2[25]'(by decide), liftSeeds4[12]'(by decide), liftSeeds21[29]'(by decide), liftSeeds7[7]'(by decide), liftSeeds7[21]'(by decide), liftSeeds25[11]'(by decide)]
theorem checked1104 : row1104.checked bank1104 = true := by decide +kernel

def row1105 : ShortRow := ⟨44762677807, [3], true, [5707687084553, 5707687821848, 7906710340618, 8008720524300, 5707823481440, 5725439558528, 5709333430976, 5724936241984], [], [(8, 0), (40, 1), (72, 2), (136, 3), (168, 4), (264, 5), (296, 6)]⟩
def bank1105 : Array TriangleSevenLiftSeed := #[liftSeeds30[25]'(by decide), liftSeeds5[7]'(by decide), liftSeeds6[0]'(by decide), liftSeeds32[17]'(by decide), liftSeeds25[11]'(by decide), liftSeeds33[20]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked1105 : row1105.checked bank1105 = true := by decide +kernel

def row1106 : ShortRow := ⟨44762677815, [3], true, [5707687084553, 7906710340618, 7906711077912, 8008720524300, 7906846737504, 7924462814592, 7908356687040, 7923959498048], [], [(8, 0), (40, 1), (72, 2), (136, 3), (168, 4), (264, 5), (296, 5)]⟩
def bank1106 : Array TriangleSevenLiftSeed := #[liftSeeds17[30]'(by decide), liftSeeds5[7]'(by decide), liftSeeds0[5]'(by decide), liftSeeds32[13]'(by decide), liftSeeds25[11]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked1106 : row1106.checked bank1106 = true := by decide +kernel

def row1107 : ShortRow := ⟨44762678799, [3], true, [5707687084553, 5707687821848, 5707819303496, 7906710340618, 8008720524300, 5725439558528], [], [(8, 0), (40, 1), (136, 2), (168, 2), (264, 0), (296, 3)]⟩
def bank1107 : Array TriangleSevenLiftSeed := #[liftSeeds30[26]'(by decide), liftSeeds22[19]'(by decide), liftSeeds32[17]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked1107 : row1107.checked bank1107 = true := by decide +kernel

def row1108 : ShortRow := ⟨44762678823, [3], true, [5707687084553, 5707819303496, 7235626411032, 7906710340618, 8008720524300, 7193249523072], [], [(8, 0), (40, 1), (136, 2), (168, 3), (264, 4), (296, 1)]⟩
def bank1108 : Array TriangleSevenLiftSeed := #[liftSeeds18[0]'(by decide), liftSeeds5[7]'(by decide), liftSeeds32[16]'(by decide), liftSeeds25[11]'(by decide), liftSeeds33[20]'(by decide)]
theorem checked1108 : row1108.checked bank1108 = true := by decide +kernel

def row1109 : ShortRow := ⟨44762681871, [3], true, [5707687084553, 5707687821848, 7467151991880, 7906710340618, 8008720524300, 5725439558528], [], [(8, 0), (40, 1), (136, 2), (168, 2), (264, 3), (296, 4)]⟩
def bank1109 : Array TriangleSevenLiftSeed := #[liftSeeds18[1]'(by decide), liftSeeds22[13]'(by decide), liftSeeds32[17]'(by decide), liftSeeds26[9]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked1109 : row1109.checked bank1109 = true := by decide +kernel

def row1110 : ShortRow := ⟨44762681879, [3], true, [5707687084553, 7467151991880, 7906710340618, 7906711077912, 8008720524300, 7924462814592], [], [(8, 0), (40, 1), (136, 2), (168, 2), (264, 3), (296, 3)]⟩
def bank1110 : Array TriangleSevenLiftSeed := #[liftSeeds18[2]'(by decide), liftSeeds22[14]'(by decide), liftSeeds32[13]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked1110 : row1110.checked bank1110 = true := by decide +kernel

def row1111 : ShortRow := ⟨44762681895, [3], true, [5707687084553, 7235626411032, 7467151991880, 7906710340618, 8008720524300, 7193249523072], [], [(8, 0), (40, 1), (136, 2), (168, 3), (264, 4), (296, 1)]⟩
def bank1111 : Array TriangleSevenLiftSeed := #[liftSeeds30[27]'(by decide), liftSeeds5[7]'(by decide), liftSeeds32[16]'(by decide), liftSeeds25[11]'(by decide), liftSeeds33[20]'(by decide)]
theorem checked1111 : row1111.checked bank1111 = true := by decide +kernel

def row1112 : ShortRow := ⟨44762682895, [3], true, [5707687084553, 5707687821848, 5707819303496, 7906710340618, 8008720524300, 5725439558528], [], [(8, 0), (40, 1), (136, 2), (168, 2), (264, 3), (296, 4)]⟩
def bank1112 : Array TriangleSevenLiftSeed := #[liftSeeds18[1]'(by decide), liftSeeds22[13]'(by decide), liftSeeds32[17]'(by decide), liftSeeds26[9]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked1112 : row1112.checked bank1112 = true := by decide +kernel

def row1113 : ShortRow := ⟨44762682903, [3], true, [5707687084553, 5707819303496, 7906710340618, 7906711077912, 8008720524300, 7924462814592], [], [(8, 0), (40, 1), (136, 2), (168, 2), (264, 3), (296, 3)]⟩
def bank1113 : Array TriangleSevenLiftSeed := #[liftSeeds18[2]'(by decide), liftSeeds22[14]'(by decide), liftSeeds32[13]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked1113 : row1113.checked bank1113 = true := by decide +kernel

def row1114 : ShortRow := ⟨44762682919, [8], true, [7193249399553, 7193249400066, 7193249523072, 7193280980288, 7195463697168, 8008720524300], [804], [(256, 0), (260, 1), (264, 2), (288, 3), (296, 4)]⟩
def bank1114 : Array TriangleSevenLiftSeed := #[liftSeeds26[8]'(by decide), liftSeeds27[4]'(by decide), liftSeeds33[20]'(by decide), liftSeeds9[23]'(by decide), liftSeeds5[7]'(by decide)]
theorem checked1114 : row1114.checked bank1114 = true := by decide +kernel

def row1115 : ShortRow := ⟨44796232207, [3], true, [5706618274376, 5707687084553, 5707687821848, 7906710340618, 8008787371020, 5724370010912, 5725439558528], [], [(8, 0), (40, 1), (136, 2), (168, 2), (264, 0)]⟩
def bank1115 : Array TriangleSevenLiftSeed := #[liftSeeds30[28]'(by decide), liftSeeds22[19]'(by decide), liftSeeds32[17]'(by decide)]
theorem checked1115 : row1115.checked bank1115 = true := by decide +kernel

def row1116 : ShortRow := ⟨44796232231, [3], true, [5707687084553, 7235693257752, 7236762805320, 7906710340618, 8008787371020, 7193249523072, 7194319070496], [], [(8, 0), (40, 1), (136, 2), (168, 3), (264, 4)]⟩
def bank1116 : Array TriangleSevenLiftSeed := #[liftSeeds30[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds32[16]'(by decide), liftSeeds25[11]'(by decide), liftSeeds33[20]'(by decide)]
theorem checked1116 : row1116.checked bank1116 = true := by decide +kernel

def row1117 : ShortRow := ⟨44796232239, [3], true, [5706618274376, 5707687084553, 5707687821848, 7906710340618, 8008787371020, 5724370010912, 5725439558528], [], [(8, 0), (40, 1), (136, 2), (168, 3), (264, 4)]⟩
def bank1117 : Array TriangleSevenLiftSeed := #[liftSeeds30[28]'(by decide), liftSeeds5[7]'(by decide), liftSeeds32[17]'(by decide), liftSeeds25[11]'(by decide), liftSeeds33[20]'(by decide)]
theorem checked1117 : row1117.checked bank1117 = true := by decide +kernel

def row1118 : ShortRow := ⟨44796232247, [3], true, [5707687084553, 7905641530440, 7906710340618, 7906711077912, 8008787371020, 7923393266976, 7924462814592], [], [(8, 0), (40, 1), (136, 2), (168, 3), (264, 4)]⟩
def bank1118 : Array TriangleSevenLiftSeed := #[liftSeeds17[30]'(by decide), liftSeeds5[7]'(by decide), liftSeeds32[13]'(by decide), liftSeeds25[11]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked1118 : row1118.checked bank1118 = true := by decide +kernel

def row1119 : ShortRow := ⟨52748632607, [0, 1, 4, 5, 7], false, [4994226144001, 5846235513474, 7906711077400, 7906846736992, 8045258769028, 5854288577282, 7906710340105, 7906720907824, 7908356686528, 7906710340618, 7898793673376, 8053311832836, 7924462814080, 4994228109953], [519], [(3, 0), (5, 1), (6, 2), (17, 3), (18, 4), (19, 5), (20, 6), (21, 7), (22, 8), (33, 9), (34, 10), (35, 9), (36, 11), (37, 9), (38, 10), (40, 12), (44, 13), (65, 14), (66, 15), (67, 14), (69, 14), (70, 16), (80, 17), (81, 14), (82, 15), (83, 14), (84, 16), (85, 14), (86, 16), (136, 18), (144, 19), (272, 20), (288, 21), (296, 22), (336, 20)]⟩
def bank1119 : Array TriangleSevenLiftSeed := #[liftSeeds13[18]'(by decide), liftSeeds15[26]'(by decide), liftSeeds16[26]'(by decide), liftSeeds2[28]'(by decide), liftSeeds2[29]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[28]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[30]'(by decide), liftSeeds5[11]'(by decide), liftSeeds31[29]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[16]'(by decide), liftSeeds23[8]'(by decide), liftSeeds23[26]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds32[30]'(by decide), liftSeeds9[22]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked1119 : row1119.checked bank1119 = true := by decide +kernel

def row1120 : ShortRow := ⟨52748632631, [0, 4, 5, 7, 8], false, [4994226144001, 7193251366018, 7906711077912, 7906846737504, 8045258769540, 7193249400066, 7906710340105, 7906720908336, 7908356687040, 8053311833348, 7898793673888, 7924462814592, 4994228109953, 7906710340618], [519], [(3, 0), (5, 1), (17, 2), (18, 3), (19, 4), (20, 5), (21, 6), (22, 7), (33, 8), (34, 9), (35, 8), (36, 10), (37, 8), (38, 9), (40, 11), (44, 12), (65, 13), (67, 13), (69, 13), (80, 14), (81, 13), (82, 15), (83, 13), (84, 16), (85, 13), (86, 16), (136, 17), (144, 18), (264, 19), (272, 20), (288, 21), (296, 19), (320, 22), (328, 19), (336, 20)]⟩
def bank1120 : Array TriangleSevenLiftSeed := #[liftSeeds13[19]'(by decide), liftSeeds15[27]'(by decide), liftSeeds2[11]'(by decide), liftSeeds2[30]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[28]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[30]'(by decide), liftSeeds5[11]'(by decide), liftSeeds31[29]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[2]'(by decide), liftSeeds6[16]'(by decide), liftSeeds23[8]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds0[10]'(by decide), liftSeeds9[24]'(by decide)]
theorem checked1120 : row1120.checked bank1120 = true := by decide +kernel

def row1121 : ShortRow := ⟨52748632727, [0, 3, 5, 7, 8], false, [4994226144001, 7898793673888, 7906710340618, 7906711077912, 7906846737504, 7908356687040, 8053311833348, 4994228109953, 7906720908336, 7906710340105, 7924462814592, 8045258769540, 7906720785448], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (19, 4), (21, 5), (33, 6), (34, 7), (35, 6), (36, 8), (37, 6), (38, 7), (65, 9), (67, 9), (69, 9), (72, 10), (76, 11), (81, 9), (83, 9), (85, 9), (130, 12), (136, 13), (144, 14), (146, 14), (258, 15), (264, 16), (272, 17), (274, 17), (288, 18), (290, 7), (320, 19), (322, 19), (328, 16), (336, 17), (338, 17)]⟩
def bank1121 : Array TriangleSevenLiftSeed := #[liftSeeds13[20]'(by decide), liftSeeds15[28]'(by decide), liftSeeds1[13]'(by decide), liftSeeds2[28]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[15]'(by decide), liftSeeds0[3]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide), liftSeeds7[24]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds9[4]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds0[10]'(by decide), liftSeeds9[25]'(by decide)]
theorem checked1121 : row1121.checked bank1121 = true := by decide +kernel

def row1122 : ShortRow := ⟨52748634647, [0, 2, 3, 5, 7], false, [4994226144001, 7898789495944, 7906720908336, 7906710340618, 7908356687040, 8053311833348, 7906842559560, 4994228109953, 7906846737504, 7898793673888, 7906710340105, 7924462814592, 8045258769540, 7906711077912], [519], [(3, 0), (5, 1), (6, 2), (12, 3), (17, 4), (19, 5), (20, 6), (21, 7), (22, 8), (33, 9), (34, 10), (35, 9), (36, 11), (37, 9), (38, 10), (40, 12), (44, 13), (65, 14), (67, 14), (68, 15), (69, 14), (70, 15), (81, 14), (83, 14), (84, 15), (85, 14), (86, 15), (130, 16), (144, 17), (146, 17), (264, 18), (288, 19), (290, 10), (296, 18)]⟩
def bank1122 : Array TriangleSevenLiftSeed := #[liftSeeds13[21]'(by decide), liftSeeds15[29]'(by decide), liftSeeds16[27]'(by decide), liftSeeds31[4]'(by decide), liftSeeds2[13]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[16]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[30]'(by decide), liftSeeds5[11]'(by decide), liftSeeds31[29]'(by decide), liftSeeds0[3]'(by decide), liftSeeds23[8]'(by decide), liftSeeds7[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked1122 : row1122.checked bank1122 = true := by decide +kernel

def row1123 : ShortRow := ⟨52748634775, [4], true, [7906711077912, 7906720908336, 4994226144001, 7908356687040, 8045258769540, 8053311833348, 4994228109953, 7924462814592], [519], [(16, 0), (17, 1), (18, 0), (19, 2), (20, 3), (21, 4), (22, 5), (80, 6), (81, 7), (82, 8), (83, 7), (84, 9), (85, 7), (86, 9), (144, 10), (146, 10), (272, 11), (274, 11), (336, 11), (338, 11)]⟩
def bank1123 : Array TriangleSevenLiftSeed := #[liftSeeds19[2]'(by decide), liftSeeds2[13]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[16]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[6]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[16]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[7]'(by decide), liftSeeds32[30]'(by decide)]
theorem checked1123 : row1123.checked bank1123 = true := by decide +kernel

def row1124 : ShortRow := ⟨52748636695, [0, 3, 4, 5, 7], false, [4994226144001, 7486954964112, 7906710340618, 7906846737504, 8045258769540, 7486451647760, 7906710340105, 7906720908336, 7924462814592, 4994228109953, 8053311833348, 7906711077912, 7898793673888, 7908356687040], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (18, 4), (19, 5), (20, 6), (21, 7), (22, 8), (33, 9), (34, 10), (35, 9), (36, 11), (37, 9), (38, 10), (40, 12), (44, 13), (65, 14), (67, 14), (69, 14), (72, 15), (76, 16), (80, 17), (81, 14), (82, 18), (83, 14), (84, 16), (85, 14), (86, 16), (130, 19), (136, 20), (264, 21), (288, 22), (290, 10), (296, 21), (328, 21)]⟩
def bank1124 : Array TriangleSevenLiftSeed := #[liftSeeds13[22]'(by decide), liftSeeds15[30]'(by decide), liftSeeds1[16]'(by decide), liftSeeds2[14]'(by decide), liftSeeds19[15]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[28]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[30]'(by decide), liftSeeds5[11]'(by decide), liftSeeds31[29]'(by decide), liftSeeds0[3]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide), liftSeeds6[7]'(by decide), liftSeeds6[16]'(by decide), liftSeeds7[14]'(by decide), liftSeeds32[13]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked1124 : row1124.checked bank1124 = true := by decide +kernel

def row1125 : ShortRow := ⟨52748636703, [3], true, [7906710340105, 7906710340618, 7906711077400, 7898793673376, 8053311832836, 7906846736992, 7908356686528, 7924462814080, 8045258769028], [], [(8, 0), (12, 1), (40, 2), (44, 3), (72, 4), (76, 5), (136, 6), (264, 7), (296, 7), (328, 7)]⟩
def bank1125 : Array TriangleSevenLiftSeed := #[liftSeeds18[3]'(by decide), liftSeeds1[16]'(by decide), liftSeeds5[11]'(by decide), liftSeeds31[29]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide), liftSeeds32[13]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked1125 : row1125.checked bank1125 = true := by decide +kernel

def row1126 : ShortRow := ⟨52748640791, [0, 1, 2, 4, 7], false, [4994226144001, 7898791707792, 7906710340618, 7906846737504, 8045258769540, 7906708374033, 8053311833348, 4994228109953, 7906708374546, 7906711077912, 7924462814592, 7906710340105, 7898793673888, 7906720908336, 7906844771408, 7908356687040], [519], [(3, 0), (5, 1), (6, 2), (12, 3), (20, 4), (33, 5), (34, 6), (35, 5), (36, 7), (37, 5), (38, 6), (44, 8), (65, 9), (66, 10), (67, 9), (68, 11), (69, 9), (70, 11), (76, 11), (130, 12), (136, 13), (258, 14), (272, 15), (290, 6), (322, 10)]⟩
def bank1126 : Array TriangleSevenLiftSeed := #[liftSeeds13[23]'(by decide), liftSeeds15[31]'(by decide), liftSeeds16[28]'(by decide), liftSeeds18[16]'(by decide), liftSeeds3[17]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[30]'(by decide), liftSeeds31[29]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[21]'(by decide), liftSeeds23[8]'(by decide), liftSeeds7[15]'(by decide), liftSeeds32[13]'(by decide), liftSeeds27[1]'(by decide), liftSeeds32[30]'(by decide)]
theorem checked1126 : row1126.checked bank1126 = true := by decide +kernel

def row1127 : ShortRow := ⟨52748640799, [0], true, [4994226144001, 4994228109953, 7906708374033, 7906710340105, 7906846736992], [519], [(1, 0), (3, 0), (5, 0), (33, 1), (35, 1), (37, 1), (65, 2), (67, 2), (69, 2)]⟩
def bank1127 : Array TriangleSevenLiftSeed := #[liftSeeds10[28]'(by decide), liftSeeds0[1]'(by decide), liftSeeds0[3]'(by decide)]
theorem checked1127 : row1127.checked bank1127 = true := by decide +kernel

def row1128 : ShortRow := ⟨52748640823, [1], true, [7193249400066, 7193251366018, 7906708374546, 7906710340618, 7906846737504], [519], [(2, 0), (3, 1), (6, 0), (34, 2), (35, 3), (38, 2), (66, 4), (67, 5), (70, 6)]⟩
def bank1128 : Array TriangleSevenLiftSeed := #[liftSeeds11[17]'(by decide), liftSeeds13[19]'(by decide), liftSeeds21[28]'(by decide), liftSeeds0[1]'(by decide), liftSeeds5[17]'(by decide), liftSeeds0[3]'(by decide), liftSeeds23[8]'(by decide)]
theorem checked1128 : row1128.checked bank1128 = true := by decide +kernel

def row1129 : ShortRow := ⟨52748698263, [5], true, [7898793673888, 7906720785448, 7906720908336, 7906846737504, 4994226144001, 8053311833348], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (288, 4), (290, 2)]⟩
def bank1129 : Array TriangleSevenLiftSeed := #[liftSeeds21[16]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked1129 : row1129.checked bank1129 = true := by decide +kernel

def row1130 : ShortRow := ⟨52748698391, [3], true, [7339850892552, 7339882349704, 7906710340105, 7906710340618, 7906711077912, 7906846737504], [], [(8, 0), (12, 1), (40, 2), (44, 3), (72, 4), (76, 5)]⟩
def bank1130 : Array TriangleSevenLiftSeed := #[liftSeeds18[4]'(by decide), liftSeeds1[18]'(by decide), liftSeeds5[11]'(by decide), liftSeeds4[19]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide)]
theorem checked1130 : row1130.checked bank1130 = true := by decide +kernel

def row1131 : ShortRow := ⟨52748700183, [5], true, [7898793673888, 7906720908336, 7906846737504, 4994226144001, 7906710340618, 8053311833348, 7906710340105], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (288, 5), (290, 2), (296, 6)]⟩
def bank1131 : Array TriangleSevenLiftSeed := #[liftSeeds21[17]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[11]'(by decide), liftSeeds0[10]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked1131 : row1131.checked bank1131 = true := by decide +kernel

def row1132 : ShortRow := ⟨52748700311, [5], true, [7898793673888, 7906720785448, 7906720908336, 7906846737504, 4994226144001, 8053311833348], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (288, 4), (290, 2)]⟩
def bank1132 : Array TriangleSevenLiftSeed := #[liftSeeds21[16]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked1132 : row1132.checked bank1132 = true := by decide +kernel

def row1133 : ShortRow := ⟨52748702231, [4], true, [7486451647760, 7486954964112, 7906711077912, 7906720908336], [519], [(16, 0), (17, 1), (18, 2), (19, 3), (20, 4), (21, 5), (22, 6), (80, 7), (81, 8), (82, 9), (83, 8), (84, 10), (85, 8), (86, 10)]⟩
def bank1133 : Array TriangleSevenLiftSeed := #[liftSeeds19[3]'(by decide), liftSeeds2[14]'(by decide), liftSeeds19[15]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[19]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[7]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[16]'(by decide), liftSeeds23[8]'(by decide)]
theorem checked1133 : row1133.checked bank1133 = true := by decide +kernel

def row1134 : ShortRow := ⟨52748706327, [3], true, [7906710340105, 7906710340618, 7906711077912, 7908254082184, 7906846737504, 8053311833348], [], [(8, 0), (12, 1), (40, 2), (44, 3), (72, 4), (76, 5), (264, 6), (296, 6), (328, 6)]⟩
def bank1134 : Array TriangleSevenLiftSeed := #[liftSeeds18[5]'(by decide), liftSeeds1[18]'(by decide), liftSeeds5[11]'(by decide), liftSeeds4[19]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked1134 : row1134.checked bank1134 = true := by decide +kernel

def row1135 : ShortRow := ⟨52748763671, [0, 2, 3, 5, 7], false, [4994226144001, 7898793673888, 7906710340618, 7906711077912, 7906846737504, 7908356687040, 8053311833348, 4994228109953, 7906720908336, 7906710340105, 7924462814592, 8045258769540, 7633042572576], [519], [(3, 0), (5, 1), (6, 2), (12, 3), (17, 4), (19, 5), (20, 6), (21, 7), (22, 8), (33, 9), (34, 10), (35, 9), (36, 11), (37, 9), (38, 10), (40, 12), (44, 13), (65, 14), (67, 14), (68, 15), (69, 14), (70, 15), (72, 16), (76, 15), (81, 14), (83, 14), (84, 15), (85, 14), (86, 15), (130, 17), (136, 18), (144, 19), (146, 19), (264, 20), (328, 20)]⟩
def bank1135 : Array TriangleSevenLiftSeed := #[liftSeeds13[24]'(by decide), liftSeeds16[0]'(by decide), liftSeeds16[29]'(by decide), liftSeeds1[19]'(by decide), liftSeeds2[17]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[20]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[30]'(by decide), liftSeeds5[2]'(by decide), liftSeeds31[29]'(by decide), liftSeeds0[3]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds7[16]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked1135 : row1135.checked bank1135 = true := by decide +kernel

def row1136 : ShortRow := ⟨52748763679, [0], true, [4994226144001, 4994228109953, 7906710340105, 7906720907824, 7906846736992], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 4), (21, 5), (33, 6), (35, 6), (37, 6), (65, 7), (67, 7), (69, 7), (81, 7), (83, 7), (85, 7)]⟩
def bank1136 : Array TriangleSevenLiftSeed := #[liftSeeds10[29]'(by decide), liftSeeds13[24]'(by decide), liftSeeds14[11]'(by decide), liftSeeds2[17]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds0[3]'(by decide)]
theorem checked1136 : row1136.checked bank1136 = true := by decide +kernel

def row1137 : ShortRow := ⟨52748763703, [1], true, [7193249400066, 7193251366018, 7906710340618, 7906720908336, 7906846737504], [519], [(2, 0), (3, 1), (6, 2), (18, 3), (19, 4), (22, 5), (34, 6), (35, 7), (38, 6), (66, 8), (67, 9), (70, 10), (82, 11), (83, 9), (86, 10)]⟩
def bank1137 : Array TriangleSevenLiftSeed := #[liftSeeds11[18]'(by decide), liftSeeds13[19]'(by decide), liftSeeds16[29]'(by decide), liftSeeds3[2]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[30]'(by decide), liftSeeds21[28]'(by decide), liftSeeds0[1]'(by decide), liftSeeds5[17]'(by decide), liftSeeds0[3]'(by decide), liftSeeds23[8]'(by decide), liftSeeds6[16]'(by decide)]
theorem checked1137 : row1137.checked bank1137 = true := by decide +kernel

def row1138 : ShortRow := ⟨52748763799, [3], true, [7906710340105, 7906710340618, 7906711077912, 7906720785448, 7908356687040, 8053311833348, 7924462814592, 8045258769540], [], [(8, 0), (12, 1), (72, 2), (76, 3), (136, 4), (264, 5), (328, 5)]⟩
def bank1138 : Array TriangleSevenLiftSeed := #[liftSeeds18[6]'(by decide), liftSeeds1[19]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide), liftSeeds32[13]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked1138 : row1138.checked bank1138 = true := by decide +kernel

def row1139 : ShortRow := ⟨52748767767, [3], true, [7906710340105, 7906710340618, 7906711077912, 7633042572576, 7908356687040, 8045258769540, 7906846737504, 8053311833348, 7898793673888, 7924462814592], [], [(8, 0), (12, 1), (40, 2), (44, 3), (72, 4), (76, 5), (136, 6), (264, 7), (328, 7)]⟩
def bank1139 : Array TriangleSevenLiftSeed := #[liftSeeds18[7]'(by decide), liftSeeds1[16]'(by decide), liftSeeds5[2]'(by decide), liftSeeds31[29]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide), liftSeeds32[13]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked1139 : row1139.checked bank1139 = true := by decide +kernel

def row1140 : ShortRow := ⟨52748829207, [3], true, [7906710340105, 7906710340618, 7906711077912, 7908254082184, 7633042572576, 7906846737504, 8053311833348], [], [(8, 0), (12, 1), (40, 2), (44, 3), (72, 4), (76, 5), (264, 6), (328, 6)]⟩
def bank1140 : Array TriangleSevenLiftSeed := #[liftSeeds18[8]'(by decide), liftSeeds1[18]'(by decide), liftSeeds5[2]'(by decide), liftSeeds4[19]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked1140 : row1140.checked bank1140 = true := by decide +kernel

def row1141 : ShortRow := ⟨52748829335, [3], true, [7906710340105, 7906710340618, 7906711077912, 7906720785448, 7908254082184, 8053311833348], [], [(8, 0), (12, 1), (72, 2), (76, 3), (264, 4), (328, 4)]⟩
def bank1141 : Array TriangleSevenLiftSeed := #[liftSeeds18[6]'(by decide), liftSeeds1[18]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked1141 : row1141.checked bank1141 = true := by decide +kernel

def row1142 : ShortRow := ⟨52748894743, [0], true, [4994226144001, 4994228109953, 7906643493409, 7906710340105], [519], [(1, 0), (3, 0), (5, 0), (17, 0), (19, 1), (21, 2), (65, 3), (67, 3), (69, 3), (81, 3), (83, 3), (85, 3)]⟩
def bank1142 : Array TriangleSevenLiftSeed := #[liftSeeds0[30]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[3]'(by decide)]
theorem checked1142 : row1142.checked bank1142 = true := by decide +kernel

def row1143 : ShortRow := ⟨52748894751, [0], true, [4994226144001, 4994228109953, 7906643493409, 7906710340105], [519], [(1, 0), (3, 0), (5, 0), (17, 0), (19, 1), (21, 2), (65, 3), (67, 3), (69, 3), (81, 3), (83, 3), (85, 3)]⟩
def bank1143 : Array TriangleSevenLiftSeed := #[liftSeeds0[30]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[3]'(by decide)]
theorem checked1143 : row1143.checked bank1143 = true := by decide +kernel

def row1144 : ShortRow := ⟨52748894775, [0], true, [4994226144001, 4994228109953, 7906643493409, 7906710340105], [519], [(1, 0), (3, 0), (5, 0), (17, 0), (19, 1), (21, 2), (65, 3), (67, 3), (69, 3), (81, 3), (83, 3), (85, 3)]⟩
def bank1144 : Array TriangleSevenLiftSeed := #[liftSeeds0[30]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[3]'(by decide)]
theorem checked1144 : row1144.checked bank1144 = true := by decide +kernel

def row1145 : ShortRow := ⟨52748896791, [0], true, [5268030309121, 5268032275073, 7906643493409, 7906710340105], [519], [(1, 0), (3, 0), (5, 0), (17, 1), (19, 2), (21, 3), (65, 4), (67, 4), (69, 4), (81, 4), (83, 4), (85, 4)]⟩
def bank1145 : Array TriangleSevenLiftSeed := #[liftSeeds0[30]'(by decide), liftSeeds2[13]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[3]'(by decide)]
theorem checked1145 : row1145.checked bank1145 = true := by decide +kernel

def row1146 : ShortRow := ⟨52748960279, [5], true, [7898793673888, 7906643493409, 7906643493922, 7906720908336, 7906846737504, 8053311833348], [], [(32, 0), (36, 1), (40, 2), (44, 1), (288, 3), (296, 4)]⟩
def bank1146 : Array TriangleSevenLiftSeed := #[liftSeeds21[18]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[11]'(by decide), liftSeeds0[10]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked1146 : row1146.checked bank1146 = true := by decide +kernel

def row1147 : ShortRow := ⟨52748962327, [3], true, [7898789495944, 7906710340105, 7906710340618, 7906711077912, 7906842559560, 8053311833348], [], [(8, 0), (12, 1), (40, 2), (44, 3), (264, 4), (296, 4)]⟩
def bank1147 : Array TriangleSevenLiftSeed := #[liftSeeds30[30]'(by decide), liftSeeds1[18]'(by decide), liftSeeds5[11]'(by decide), liftSeeds4[19]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked1147 : row1147.checked bank1147 = true := by decide +kernel

def row1148 : ShortRow := ⟨52749093399, [7], true, [5268032275073, 7898789495944, 7898793673888, 7908289840272, 7908356687040, 7924462814592, 8045258769540], [], [(128, 0), (130, 1)]⟩
def bank1148 : Array TriangleSevenLiftSeed := #[liftSeeds23[30]'(by decide), liftSeeds7[16]'(by decide)]
theorem checked1148 : row1148.checked bank1148 = true := by decide +kernel

def row1149 : ShortRow := ⟨52749156887, [5], true, [7898793673888, 7906679620648, 7906720908336, 7906846737504, 4994226144001, 8053311833348], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (288, 4), (290, 2)]⟩
def bank1149 : Array TriangleSevenLiftSeed := #[liftSeeds4[7]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[22]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked1149 : row1149.checked bank1149 = true := by decide +kernel

def row1150 : ShortRow := ⟨52749156895, [5], true, [7898793673376, 7906679620136, 7906720907824, 7906846736992, 4994226144001, 5854288577282, 8053311832836], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (288, 4)]⟩
def bank1150 : Array TriangleSevenLiftSeed := #[liftSeeds4[7]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[22]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked1150 : row1150.checked bank1150 = true := by decide +kernel

def row1151 : ShortRow := ⟨52749156919, [5], true, [7898793673888, 7906679620648, 7906720908336, 7906846737504, 4994226144001, 7193249400066, 8053311833348], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (288, 4)]⟩
def bank1151 : Array TriangleSevenLiftSeed := #[liftSeeds4[7]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[22]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked1151 : row1151.checked bank1151 = true := by decide +kernel

def row1152 : ShortRow := ⟨52749157015, [5], true, [7898793673888, 7906679620648, 7906720908336, 7906846737504, 4994226144001, 8053311833348], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (288, 4), (290, 2)]⟩
def bank1152 : Array TriangleSevenLiftSeed := #[liftSeeds4[7]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[22]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked1152 : row1152.checked bank1152 = true := by decide +kernel

def row1153 : ShortRow := ⟨52749157143, [3], true, [7339850892552, 7339882349704, 7906679620648, 7906710340105, 7906710340618, 7906711077912], [], [(8, 0), (12, 1), (72, 2), (76, 3)]⟩
def bank1153 : Array TriangleSevenLiftSeed := #[liftSeeds18[4]'(by decide), liftSeeds1[21]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide)]
theorem checked1153 : row1153.checked bank1153 = true := by decide +kernel

def row1154 : ShortRow := ⟨52749158935, [3], true, [7898789495944, 7906679620648, 7906710340105, 7906710340618, 7906711077912, 7906842559560, 8053311833348], [], [(8, 0), (12, 1), (264, 2)]⟩
def bank1154 : Array TriangleSevenLiftSeed := #[liftSeeds18[9]'(by decide), liftSeeds31[4]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked1154 : row1154.checked bank1154 = true := by decide +kernel

def row1155 : ShortRow := ⟨52749159063, [3], true, [7898789495944, 7906679620648, 7906710340105, 7906710340618, 7906711077912, 7906842559560, 8053311833348], [], [(8, 0), (12, 1), (264, 2)]⟩
def bank1155 : Array TriangleSevenLiftSeed := #[liftSeeds18[9]'(by decide), liftSeeds31[4]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked1155 : row1155.checked bank1155 = true := by decide +kernel

def row1156 : ShortRow := ⟨52749222423, [5], true, [7898793673888, 7906679620648, 7906720908336, 7906846737504, 4994226144001, 8053311833348], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (288, 4), (290, 2)]⟩
def bank1156 : Array TriangleSevenLiftSeed := #[liftSeeds4[7]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked1156 : row1156.checked bank1156 = true := by decide +kernel

def row1157 : ShortRow := ⟨52749222551, [3], true, [7906679620648, 7906710340105, 7906710340618, 7906711077912, 7908254082184, 8053311833348], [], [(8, 0), (12, 1), (72, 2), (76, 3), (264, 4), (328, 4)]⟩
def bank1157 : Array TriangleSevenLiftSeed := #[liftSeeds30[31]'(by decide), liftSeeds1[18]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked1157 : row1157.checked bank1157 = true := by decide +kernel

def row1158 : ShortRow := ⟨52749222679, [3], true, [7339850892552, 7339882349704, 7906679620648, 7906710340105, 7906710340618, 7906711077912], [], [(8, 0), (12, 1), (72, 2), (76, 3)]⟩
def bank1158 : Array TriangleSevenLiftSeed := #[liftSeeds18[4]'(by decide), liftSeeds1[18]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide)]
theorem checked1158 : row1158.checked bank1158 = true := by decide +kernel

def row1159 : ShortRow := ⟨52749224471, [3], true, [7898789495944, 7906679620648, 7906710340105, 7906710340618, 7906711077912, 7906842559560, 8053311833348], [], [(8, 0), (12, 1), (264, 2)]⟩
def bank1159 : Array TriangleSevenLiftSeed := #[liftSeeds18[9]'(by decide), liftSeeds1[18]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked1159 : row1159.checked bank1159 = true := by decide +kernel

def row1160 : ShortRow := ⟨52749287959, [5], true, [7633042572576, 7898793673888, 7906679620648, 7906720908336, 7906846737504], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2)]⟩
def bank1160 : Array TriangleSevenLiftSeed := #[liftSeeds4[7]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[22]'(by decide)]
theorem checked1160 : row1160.checked bank1160 = true := by decide +kernel

def row1161 : ShortRow := ⟨52749288087, [7], true, [4994228109953, 7898793673888, 7908356687040, 7924462814592, 8045258769540, 7906710340618, 7906711077912], [], [(128, 0), (130, 1), (136, 2), (144, 3), (146, 3)]⟩
def bank1161 : Array TriangleSevenLiftSeed := #[liftSeeds32[8]'(by decide), liftSeeds7[16]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked1161 : row1161.checked bank1161 = true := by decide +kernel

def row1162 : ShortRow := ⟨52749353495, [3], true, [7906679620648, 7906710340105, 7906710340618, 7906711077912, 7908254082184, 8053311833348], [], [(8, 0), (12, 1), (72, 2), (76, 3), (264, 4), (328, 4)]⟩
def bank1162 : Array TriangleSevenLiftSeed := #[liftSeeds17[2]'(by decide), liftSeeds1[18]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked1162 : row1162.checked bank1162 = true := by decide +kernel

def row1163 : ShortRow := ⟨52749353623, [7], true, [4994228109953, 7898793673888, 7908254082184, 7908356687040, 7924462814592, 8045258769540], [], [(128, 0), (130, 1), (144, 2), (146, 2)]⟩
def bank1163 : Array TriangleSevenLiftSeed := #[liftSeeds32[8]'(by decide), liftSeeds7[16]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked1163 : row1163.checked bank1163 = true := by decide +kernel

def row1164 : ShortRow := ⟨52749419031, [5], true, [7898793673888, 7906643493409, 7906643493922, 7906679620648, 7906720908336, 7906846737504, 8053311833348], [], [(32, 0), (36, 1), (288, 2)]⟩
def bank1164 : Array TriangleSevenLiftSeed := #[liftSeeds4[7]'(by decide), liftSeeds4[22]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked1164 : row1164.checked bank1164 = true := by decide +kernel

def row1165 : ShortRow := ⟨52749419039, [5], true, [7898793673376, 7906643493409, 7906643493922, 7906679620136, 7906720907824, 7906846736992, 8053311832836], [], [(32, 0), (36, 1), (288, 2)]⟩
def bank1165 : Array TriangleSevenLiftSeed := #[liftSeeds4[7]'(by decide), liftSeeds4[22]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked1165 : row1165.checked bank1165 = true := by decide +kernel

def row1166 : ShortRow := ⟨52749419063, [5], true, [7898793673888, 7906643493409, 7906643493922, 7906679620648, 7906720908336, 7906846737504, 8053311833348], [], [(32, 0), (36, 1), (288, 2)]⟩
def bank1166 : Array TriangleSevenLiftSeed := #[liftSeeds4[7]'(by decide), liftSeeds4[22]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked1166 : row1166.checked bank1166 = true := by decide +kernel

def row1167 : ShortRow := ⟨52749484567, [5], true, [7898793673888, 7906643493409, 7906643493922, 7906679620648, 7906720908336, 7906846737504, 8053311833348], [], [(32, 0), (36, 1), (288, 2)]⟩
def bank1167 : Array TriangleSevenLiftSeed := #[liftSeeds4[7]'(by decide), liftSeeds4[19]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked1167 : row1167.checked bank1167 = true := by decide +kernel

def row1168 : ShortRow := ⟨52749550111, [5], true, [7633042572064, 7898793673376, 7906643493409, 7906643493922, 7906679620136, 7906720907824, 7906846736992], [], [(32, 0), (36, 1)]⟩
def bank1168 : Array TriangleSevenLiftSeed := #[liftSeeds33[13]'(by decide), liftSeeds4[22]'(by decide)]
theorem checked1168 : row1168.checked bank1168 = true := by decide +kernel

def row1169 : ShortRow := ⟨52749550135, [5], true, [7633042572576, 7898793673888, 7906643493409, 7906643493922, 7906679620648, 7906720908336, 7906846737504], [], [(32, 0), (36, 1)]⟩
def bank1169 : Array TriangleSevenLiftSeed := #[liftSeeds33[13]'(by decide), liftSeeds4[22]'(by decide)]
theorem checked1169 : row1169.checked bank1169 = true := by decide +kernel

def row1170 : ShortRow := ⟨52749615639, [5], true, [7633042572576, 7898793673888, 7906643493409, 7906643493922, 7906679620648, 7906720908336, 7906846737504], [], [(32, 0), (36, 1)]⟩
def bank1170 : Array TriangleSevenLiftSeed := #[liftSeeds33[13]'(by decide), liftSeeds4[19]'(by decide)]
theorem checked1170 : row1170.checked bank1170 = true := by decide +kernel

def row1171 : ShortRow := ⟨52752826903, [5], true, [7898793673888, 7906720908336, 7906846737504, 4994226144001, 7906710340618, 8008720647180, 8053311833348, 7906710340105, 7922248516872], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (288, 5), (290, 2)]⟩
def bank1171 : Array TriangleSevenLiftSeed := #[liftSeeds4[8]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[30]'(by decide), liftSeeds5[3]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked1171 : row1171.checked bank1171 = true := by decide +kernel

def row1172 : ShortRow := ⟨52752892439, [5], true, [7898793673888, 7906720908336, 7906846737504, 4994226144001, 7906710340618, 8008720647180, 8053311833348, 7906710340105, 7922248516872], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (288, 5), (290, 2)]⟩
def bank1172 : Array TriangleSevenLiftSeed := #[liftSeeds4[8]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[3]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked1172 : row1172.checked bank1172 = true := by decide +kernel

def row1173 : ShortRow := ⟨52757021207, [4], true, [7906711077912, 7906720908336, 4994226144001, 7908356687040, 8045258769540, 7779507668288, 4994228109953, 7924462814592, 8053311833348], [519], [(16, 0), (17, 1), (18, 0), (19, 1), (20, 0), (21, 1), (22, 2), (80, 3), (81, 4), (82, 5), (83, 4), (84, 6), (85, 4), (86, 6), (144, 7), (146, 7), (272, 8), (274, 8)]⟩
def bank1173 : Array TriangleSevenLiftSeed := #[liftSeeds2[9]'(by decide), liftSeeds2[21]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[11]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[16]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[7]'(by decide), liftSeeds32[30]'(by decide)]
theorem checked1173 : row1173.checked bank1173 = true := by decide +kernel

def row1174 : ShortRow := ⟨52757021215, [4], true, [7906711077400, 7906720907824, 4994226144001, 5846235513474, 7779507667776, 8045258769028, 4994228109953, 5854288577282, 7908356686528, 7924462814080, 8053311832836], [519], [(16, 0), (17, 1), (18, 0), (19, 1), (20, 0), (21, 1), (22, 2), (80, 3), (81, 4), (82, 5), (83, 4), (84, 6), (85, 4), (86, 6), (144, 7), (272, 8)]⟩
def bank1174 : Array TriangleSevenLiftSeed := #[liftSeeds2[9]'(by decide), liftSeeds2[21]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[11]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[16]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[7]'(by decide), liftSeeds32[30]'(by decide)]
theorem checked1174 : row1174.checked bank1174 = true := by decide +kernel

def row1175 : ShortRow := ⟨52757021239, [4], true, [7906711077912, 7906720908336, 4994226144001, 7193251366018, 7779507668288, 8045258769540, 4994228109953, 7193249400066, 7908356687040, 7924462814592, 8053311833348], [519], [(16, 0), (17, 1), (18, 2), (19, 1), (20, 0), (21, 1), (22, 3), (80, 4), (81, 5), (82, 6), (83, 5), (84, 7), (85, 5), (86, 7), (144, 8), (272, 9)]⟩
def bank1175 : Array TriangleSevenLiftSeed := #[liftSeeds2[9]'(by decide), liftSeeds2[21]'(by decide), liftSeeds2[30]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[11]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[16]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[7]'(by decide), liftSeeds32[30]'(by decide)]
theorem checked1175 : row1175.checked bank1175 = true := by decide +kernel

def row1176 : ShortRow := ⟨52757021335, [3], true, [7906710340105, 7906710340618, 7906711077912, 7906720785448, 7779507668288, 8045258769540, 7908356687040, 7924462814592, 8053311833348], [], [(8, 0), (12, 1), (72, 2), (76, 3), (136, 4), (264, 5)]⟩
def bank1176 : Array TriangleSevenLiftSeed := #[liftSeeds18[10]'(by decide), liftSeeds1[23]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide), liftSeeds32[13]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked1176 : row1176.checked bank1176 = true := by decide +kernel

def row1177 : ShortRow := ⟨52757086743, [3], true, [7779405063432, 7906710340105, 7906710340618, 7906711077912, 7908254082184, 7906846737504], [], [(8, 0), (12, 1), (40, 2), (44, 3), (72, 4), (76, 5)]⟩
def bank1177 : Array TriangleSevenLiftSeed := #[liftSeeds18[11]'(by decide), liftSeeds1[18]'(by decide), liftSeeds5[4]'(by decide), liftSeeds4[19]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide)]
theorem checked1177 : row1177.checked bank1177 = true := by decide +kernel

def row1178 : ShortRow := ⟨52757545495, [5], true, [7761891591456, 7898793673888, 7906679620648, 7906720908336, 7906846737504], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2)]⟩
def bank1178 : Array TriangleSevenLiftSeed := #[liftSeeds4[7]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[22]'(by decide)]
theorem checked1178 : row1178.checked bank1178 = true := by decide +kernel

def row1179 : ShortRow := ⟨52757545623, [7], true, [4994228109953, 7898793673888, 7908356687040, 7924462814592, 8045258769540, 7906710340618, 7906711077912], [], [(128, 0), (130, 1), (136, 2), (144, 3), (146, 3)]⟩
def bank1179 : Array TriangleSevenLiftSeed := #[liftSeeds32[9]'(by decide), liftSeeds7[18]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked1179 : row1179.checked bank1179 = true := by decide +kernel

def row1180 : ShortRow := ⟨52757611031, [3], true, [7779405063432, 7906679620648, 7906710340105, 7906710340618, 7906711077912, 7908254082184], [], [(8, 0), (12, 1), (72, 2), (76, 3)]⟩
def bank1180 : Array TriangleSevenLiftSeed := #[liftSeeds17[8]'(by decide), liftSeeds1[18]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide)]
theorem checked1180 : row1180.checked bank1180 = true := by decide +kernel

def row1181 : ShortRow := ⟨52815741463, [3], true, [7906710340105, 7906710340618, 7906711077912, 7898793673888, 7923959498048, 8036702389316, 8053311833348, 7906846737504, 7908356687040, 7924462814592, 8045258769540], [], [(8, 0), (12, 1), (40, 2), (44, 3), (72, 4), (136, 5), (264, 6), (296, 6)]⟩
def bank1181 : Array TriangleSevenLiftSeed := #[liftSeeds1[12]'(by decide), liftSeeds1[26]'(by decide), liftSeeds5[11]'(by decide), liftSeeds31[29]'(by decide), liftSeeds0[5]'(by decide), liftSeeds32[13]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked1181 : row1181.checked bank1181 = true := by decide +kernel

def row1182 : ShortRow := ⟨52815745559, [8], true, [4994257601281, 7494504711440, 7923959498048, 7924462814592, 8053311833348, 7906710340618], [], [(256, 0), (258, 1), (264, 2), (288, 3), (290, 4), (296, 2)]⟩
def bank1182 : Array TriangleSevenLiftSeed := #[liftSeeds26[18]'(by decide), liftSeeds9[7]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked1182 : row1182.checked bank1182 = true := by decide +kernel

def row1183 : ShortRow := ⟨53285503535, [0], true, [5707687084553, 7193249399553, 7193251365505, 5707697652272, 5707823481440], [519], [(1, 0), (3, 1), (5, 0), (17, 2), (19, 2), (21, 2), (33, 3), (35, 3), (37, 3), (65, 4), (67, 5), (69, 4), (81, 2), (83, 2), (85, 2)]⟩
def bank1183 : Array TriangleSevenLiftSeed := #[liftSeeds10[30]'(by decide), liftSeeds13[25]'(by decide), liftSeeds2[25]'(by decide), liftSeeds21[27]'(by decide), liftSeeds5[15]'(by decide), liftSeeds5[16]'(by decide)]
theorem checked1183 : row1183.checked bank1183 = true := by decide +kernel

def row1184 : ShortRow := ⟨53285503543, [0, 3, 4, 5, 7], false, [4994226144001, 7193251366018, 7906711077912, 7906846737504, 8008720524300, 7906720908336, 7908356687040, 7193249400066, 7898793673888, 5707687084553, 8045258769540, 7906710340618, 7924462814592, 8053311833348, 4994228109953], [519], [(3, 0), (5, 1), (17, 2), (18, 3), (19, 2), (20, 4), (21, 2), (22, 5), (33, 6), (34, 7), (35, 6), (36, 8), (37, 6), (38, 7), (40, 9), (65, 10), (67, 10), (69, 10), (72, 11), (80, 12), (81, 10), (82, 12), (83, 10), (84, 13), (85, 10), (86, 13), (136, 14), (144, 15), (264, 16), (272, 17), (288, 18), (296, 16), (328, 16), (336, 17)]⟩
def bank1184 : Array TriangleSevenLiftSeed := #[liftSeeds13[19]'(by decide), liftSeeds15[27]'(by decide), liftSeeds2[25]'(by decide), liftSeeds3[9]'(by decide), liftSeeds19[20]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds0[3]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[12]'(by decide), liftSeeds23[8]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked1184 : row1184.checked bank1184 = true := by decide +kernel

def row1185 : ShortRow := ⟨53285503567, [1, 2, 3, 5, 7], false, [5699770417824, 5707687084553, 5854288577282, 5707687821848, 5707823481440, 5709333430976, 8053311832836, 5707697652272, 5846235513474, 8008720524300, 5725439558528, 8045258769028, 5707697529384, 7906710340618], [519], [(3, 0), (5, 1), (6, 2), (18, 3), (19, 3), (20, 4), (21, 4), (22, 3), (33, 5), (34, 6), (35, 5), (36, 7), (37, 5), (38, 6), (66, 8), (67, 8), (68, 9), (69, 9), (70, 8), (72, 10), (82, 3), (83, 3), (84, 9), (85, 9), (86, 3), (129, 11), (136, 12), (144, 13), (145, 13), (264, 14), (288, 15), (289, 5), (328, 10)]⟩
def bank1185 : Array TriangleSevenLiftSeed := #[liftSeeds12[26]'(by decide), liftSeeds16[1]'(by decide), liftSeeds16[18]'(by decide), liftSeeds3[8]'(by decide), liftSeeds3[26]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds4[26]'(by decide), liftSeeds5[16]'(by decide), liftSeeds23[9]'(by decide), liftSeeds6[0]'(by decide), liftSeeds24[26]'(by decide), liftSeeds32[17]'(by decide), liftSeeds8[11]'(by decide), liftSeeds9[18]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked1185 : row1185.checked bank1185 = true := by decide +kernel

def row1186 : ShortRow := ⟨53285503783, [0, 3, 5, 7, 8], false, [5707687084553, 7193249400066, 7193253455040, 7195361092656, 8008720524300, 7193249399553, 7193251366018, 7193347826784, 7193249523072, 7235626411032, 7193251365505, 7324210111528, 7193349792928, 7906710340618], [519], [(3, 0), (5, 1), (17, 2), (19, 2), (21, 2), (33, 3), (34, 4), (35, 3), (36, 5), (37, 5), (38, 5), (65, 6), (67, 6), (69, 6), (72, 7), (81, 2), (83, 2), (85, 2), (132, 8), (136, 9), (144, 10), (148, 10), (260, 11), (264, 12), (272, 13), (276, 13), (288, 14), (292, 5), (320, 15), (324, 16), (328, 12), (336, 17), (340, 17)]⟩
def bank1186 : Array TriangleSevenLiftSeed := #[liftSeeds12[27]'(by decide), liftSeeds15[3]'(by decide), liftSeeds2[25]'(by decide), liftSeeds4[12]'(by decide), liftSeeds4[14]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[15]'(by decide), liftSeeds6[1]'(by decide), liftSeeds25[8]'(by decide), liftSeeds32[16]'(by decide), liftSeeds8[12]'(by decide), liftSeeds27[2]'(by decide), liftSeeds33[20]'(by decide), liftSeeds33[2]'(by decide), liftSeeds9[23]'(by decide), liftSeeds27[20]'(by decide), liftSeeds33[5]'(by decide), liftSeeds6[12]'(by decide)]
theorem checked1186 : row1186.checked bank1186 = true := by decide +kernel

def row1187 : ShortRow := ⟨53285504527, [1], true, [5846235513474, 5854288577282, 7906710340618, 5707697652272, 5707823481440], [519], [(2, 0), (3, 1), (6, 0), (18, 2), (19, 2), (22, 2), (34, 3), (35, 4), (38, 3), (66, 5), (67, 5), (70, 5), (82, 2), (83, 2), (86, 2)]⟩
def bank1187 : Array TriangleSevenLiftSeed := #[liftSeeds11[19]'(by decide), liftSeeds12[28]'(by decide), liftSeeds3[8]'(by decide), liftSeeds4[13]'(by decide), liftSeeds21[27]'(by decide), liftSeeds5[16]'(by decide)]
theorem checked1187 : row1187.checked bank1187 = true := by decide +kernel

def row1188 : ShortRow := ⟨53285504591, [1], true, [5846235513474, 5854288577282, 7906710340618, 5707697652272, 5707823481440], [519], [(2, 0), (3, 1), (6, 2), (18, 3), (19, 3), (22, 3), (34, 4), (35, 5), (38, 4), (66, 6), (67, 6), (70, 6), (82, 3), (83, 3), (86, 3)]⟩
def bank1188 : Array TriangleSevenLiftSeed := #[liftSeeds11[19]'(by decide), liftSeeds12[26]'(by decide), liftSeeds16[18]'(by decide), liftSeeds3[8]'(by decide), liftSeeds4[13]'(by decide), liftSeeds21[27]'(by decide), liftSeeds5[16]'(by decide)]
theorem checked1188 : row1188.checked bank1188 = true := by decide +kernel

def row1189 : ShortRow := ⟨53285507623, [1], true, [7193249400066, 7193251366018, 7906710340618, 7193347826784, 7195361092656], [519], [(2, 0), (3, 0), (6, 0), (18, 1), (19, 2), (22, 1), (34, 3), (35, 4), (38, 5), (66, 6), (67, 7), (70, 6), (82, 8), (83, 2), (86, 8)]⟩
def bank1189 : Array TriangleSevenLiftSeed := #[liftSeeds11[20]'(by decide), liftSeeds3[9]'(by decide), liftSeeds2[25]'(by decide), liftSeeds4[14]'(by decide), liftSeeds4[12]'(by decide), liftSeeds21[29]'(by decide), liftSeeds23[7]'(by decide), liftSeeds5[15]'(by decide), liftSeeds6[12]'(by decide)]
theorem checked1189 : row1189.checked bank1189 = true := by decide +kernel

def row1190 : ShortRow := ⟨53285507879, [1], true, [7193249400066, 7193251366018, 7906710340618, 7193347826784, 7195361092656], [519], [(2, 0), (3, 1), (6, 0), (18, 2), (19, 3), (22, 2), (34, 4), (35, 5), (38, 6), (66, 7), (67, 8), (70, 7), (82, 9), (83, 3), (86, 9)]⟩
def bank1190 : Array TriangleSevenLiftSeed := #[liftSeeds11[20]'(by decide), liftSeeds12[27]'(by decide), liftSeeds3[9]'(by decide), liftSeeds2[25]'(by decide), liftSeeds4[14]'(by decide), liftSeeds4[12]'(by decide), liftSeeds21[29]'(by decide), liftSeeds23[7]'(by decide), liftSeeds5[15]'(by decide), liftSeeds6[12]'(by decide)]
theorem checked1190 : row1190.checked bank1190 = true := by decide +kernel

def row1191 : ShortRow := ⟨53285511695, [1], true, [5846235513474, 5854288577282, 7906708374546, 7906710340618, 5707823481440], [519], [(2, 0), (3, 1), (6, 2), (34, 3), (35, 4), (38, 3), (66, 5), (67, 5), (70, 5)]⟩
def bank1191 : Array TriangleSevenLiftSeed := #[liftSeeds11[21]'(by decide), liftSeeds13[25]'(by decide), liftSeeds16[19]'(by decide), liftSeeds4[13]'(by decide), liftSeeds21[27]'(by decide), liftSeeds5[16]'(by decide)]
theorem checked1191 : row1191.checked bank1191 = true := by decide +kernel

def row1192 : ShortRow := ⟨53285511719, [1], true, [7193249400066, 7193251366018, 7906708374546, 7906710340618, 7193347826784], [519], [(2, 0), (3, 0), (6, 0), (34, 1), (35, 2), (38, 3), (66, 4), (67, 5), (70, 4)]⟩
def bank1192 : Array TriangleSevenLiftSeed := #[liftSeeds11[22]'(by decide), liftSeeds4[14]'(by decide), liftSeeds4[12]'(by decide), liftSeeds21[29]'(by decide), liftSeeds23[7]'(by decide), liftSeeds5[15]'(by decide)]
theorem checked1192 : row1192.checked bank1192 = true := by decide +kernel

def row1193 : ShortRow := ⟨53285511727, [0], true, [5707685118481, 5707687084553, 7193249399553, 7193251365505, 5707823481440], [519], [(1, 0), (3, 1), (5, 2), (33, 3), (35, 3), (37, 3), (65, 4), (67, 5), (69, 4)]⟩
def bank1193 : Array TriangleSevenLiftSeed := #[liftSeeds10[17]'(by decide), liftSeeds11[22]'(by decide), liftSeeds15[9]'(by decide), liftSeeds21[27]'(by decide), liftSeeds5[15]'(by decide), liftSeeds5[16]'(by decide)]
theorem checked1193 : row1193.checked bank1193 = true := by decide +kernel

def row1194 : ShortRow := ⟨53285511735, [1], true, [7193249400066, 7193251366018, 7906708374546, 7906710340618, 7906846737504], [519], [(2, 0), (3, 0), (6, 0), (34, 1), (35, 2), (38, 1), (66, 3), (67, 4), (70, 5)]⟩
def bank1194 : Array TriangleSevenLiftSeed := #[liftSeeds11[22]'(by decide), liftSeeds21[28]'(by decide), liftSeeds0[1]'(by decide), liftSeeds23[7]'(by decide), liftSeeds0[3]'(by decide), liftSeeds23[8]'(by decide)]
theorem checked1194 : row1194.checked bank1194 = true := by decide +kernel

def row1195 : ShortRow := ⟨53285536271, [5], true, [5699770417824, 5707697652272, 5707823481440, 5707687084553, 5854288577282, 8008720524300, 8053311832836, 7906710340618], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 0), (288, 4), (289, 1), (296, 4)]⟩
def bank1195 : Array TriangleSevenLiftSeed := #[liftSeeds21[19]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds4[26]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked1195 : row1195.checked bank1195 = true := by decide +kernel

def row1196 : ShortRow := ⟨53285536335, [5], true, [5699770417824, 5707697529384, 5707697652272, 5707823481440, 5854288577282, 8053311832836], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (288, 4), (289, 1)]⟩
def bank1196 : Array TriangleSevenLiftSeed := #[liftSeeds21[19]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds4[26]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked1196 : row1196.checked bank1196 = true := by decide +kernel

def row1197 : ShortRow := ⟨53285537295, [5], true, [5699770417824, 5707697652272, 5707823481440, 5707687084553, 5854288577282, 8008720524300, 8053311832836, 7906710340618], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 0), (288, 4), (289, 1), (296, 4)]⟩
def bank1197 : Array TriangleSevenLiftSeed := #[liftSeeds21[19]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds4[26]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked1197 : row1197.checked bank1197 = true := by decide +kernel

def row1198 : ShortRow := ⟨53285537359, [5], true, [5699770417824, 5707697529384, 5707697652272, 5707823481440, 5854288577282, 8053311832836], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (288, 4), (289, 1)]⟩
def bank1198 : Array TriangleSevenLiftSeed := #[liftSeeds21[19]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds4[26]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked1198 : row1198.checked bank1198 = true := by decide +kernel

def row1199 : ShortRow := ⟨53285634583, [3], true, [5707687084553, 7613522715784, 7906710340618, 7906711077912, 8008720524300, 7633042572576, 7906846737504], [], [(8, 0), (40, 1), (72, 2), (264, 3), (328, 3)]⟩
def bank1199 : Array TriangleSevenLiftSeed := #[liftSeeds18[12]'(by decide), liftSeeds5[2]'(by decide), liftSeeds0[5]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked1199 : row1199.checked bank1199 = true := by decide +kernel

def row1200 : ShortRow := ⟨53285634599, [5], true, [7193347826784, 7193349792928, 7195361092656, 5707687084553, 7193249400066, 8008720524300, 7193249399553, 7906710340618], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 3), (38, 3), (40, 4), (288, 5), (292, 3), (296, 4)]⟩
def bank1200 : Array TriangleSevenLiftSeed := #[liftSeeds21[20]'(by decide), liftSeeds4[12]'(by decide), liftSeeds4[14]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds9[23]'(by decide)]
theorem checked1200 : row1200.checked bank1200 = true := by decide +kernel

def row1201 : ShortRow := ⟨53285634711, [3], true, [5707687084553, 7613522715784, 7906710340618, 7906711077912, 7906720785448, 8008720524300], [], [(8, 0), (72, 1), (264, 2), (328, 2)]⟩
def bank1201 : Array TriangleSevenLiftSeed := #[liftSeeds18[6]'(by decide), liftSeeds0[5]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked1201 : row1201.checked bank1201 = true := by decide +kernel

def row1202 : ShortRow := ⟨53285634855, [5], true, [7193347826784, 7193349792928, 7195361092656, 7324210111528, 7193249399553, 7193249400066], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 3), (38, 3), (288, 4), (292, 3)]⟩
def bank1202 : Array TriangleSevenLiftSeed := #[liftSeeds21[20]'(by decide), liftSeeds4[12]'(by decide), liftSeeds4[14]'(by decide), liftSeeds21[29]'(by decide), liftSeeds9[23]'(by decide)]
theorem checked1202 : row1202.checked bank1202 = true := by decide +kernel

def row1203 : ShortRow := ⟨53285638695, [8], true, [7193249399553, 7193249400066, 7193249523072, 7195361092656, 7235626411032, 7193347826784, 8008720524300, 7467151991880], [836], [(256, 0), (260, 1), (264, 2), (272, 3), (276, 3), (288, 4), (292, 5), (296, 6), (320, 7), (336, 8)]⟩
def bank1203 : Array TriangleSevenLiftSeed := #[liftSeeds32[27]'(by decide), liftSeeds27[4]'(by decide), liftSeeds33[20]'(by decide), liftSeeds33[2]'(by decide), liftSeeds9[23]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds27[25]'(by decide), liftSeeds6[12]'(by decide)]
theorem checked1203 : row1203.checked bank1203 = true := by decide +kernel

def row1204 : ShortRow := ⟨53285638951, [5], true, [7193347826784, 7193349792928, 7195361092656, 7324210111528, 7193249399553, 7193249400066], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 3), (38, 3), (288, 4), (292, 3)]⟩
def bank1204 : Array TriangleSevenLiftSeed := #[liftSeeds21[20]'(by decide), liftSeeds4[12]'(by decide), liftSeeds4[14]'(by decide), liftSeeds21[29]'(by decide), liftSeeds9[23]'(by decide)]
theorem checked1204 : row1204.checked bank1204 = true := by decide +kernel

def row1205 : ShortRow := ⟨53285765647, [1], true, [5846235513474, 5854288577282, 7906643493922, 7906710340618], [519], [(2, 0), (3, 1), (6, 0), (18, 2), (19, 2), (22, 2), (66, 3), (67, 3), (70, 3), (82, 2), (83, 2), (86, 2)]⟩
def bank1205 : Array TriangleSevenLiftSeed := #[liftSeeds11[23]'(by decide), liftSeeds13[25]'(by decide), liftSeeds3[8]'(by decide), liftSeeds5[16]'(by decide)]
theorem checked1205 : row1205.checked bank1205 = true := by decide +kernel

def row1206 : ShortRow := ⟨53285765671, [0], true, [5707620237857, 5707687084553, 7193249399553, 7193251365505], [519], [(1, 0), (3, 0), (5, 0), (17, 1), (19, 1), (21, 1), (65, 2), (67, 2), (69, 2), (81, 1), (83, 1), (85, 1)]⟩
def bank1206 : Array TriangleSevenLiftSeed := #[liftSeeds10[31]'(by decide), liftSeeds2[25]'(by decide), liftSeeds5[15]'(by decide)]
theorem checked1206 : row1206.checked bank1206 = true := by decide +kernel

def row1207 : ShortRow := ⟨53285765679, [0], true, [5707620237857, 5707687084553, 7193249399553, 7193251365505], [519], [(1, 0), (3, 0), (5, 0), (17, 1), (19, 1), (21, 1), (65, 2), (67, 3), (69, 2), (81, 1), (83, 1), (85, 1)]⟩
def bank1207 : Array TriangleSevenLiftSeed := #[liftSeeds10[31]'(by decide), liftSeeds2[25]'(by decide), liftSeeds5[15]'(by decide), liftSeeds5[16]'(by decide)]
theorem checked1207 : row1207.checked bank1207 = true := by decide +kernel

def row1208 : ShortRow := ⟨53285765687, [0], true, [4994226144001, 4994228109953, 5707620237857, 5707687084553], [519], [(1, 0), (3, 0), (5, 0), (17, 1), (19, 1), (21, 1), (65, 2), (67, 2), (69, 2), (81, 2), (83, 2), (85, 2)]⟩
def bank1208 : Array TriangleSevenLiftSeed := #[liftSeeds0[30]'(by decide), liftSeeds2[25]'(by decide), liftSeeds0[3]'(by decide)]
theorem checked1208 : row1208.checked bank1208 = true := by decide +kernel

def row1209 : ShortRow := ⟨53285766671, [3], true, [5699766239880, 5707687084553, 5707687821848, 5707819303496, 7906710340618, 8008720524300], [], [(8, 0), (40, 0), (264, 0), (296, 1)]⟩
def bank1209 : Array TriangleSevenLiftSeed := #[liftSeeds31[0]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked1209 : row1209.checked bank1209 = true := by decide +kernel

def row1210 : ShortRow := ⟨53285769767, [3], true, [5707687084553, 7467151991880, 7467153958024, 7470171890712, 7906710340618, 8008720524300], [], [(8, 0), (40, 1), (264, 2), (296, 1)]⟩
def bank1210 : Array TriangleSevenLiftSeed := #[liftSeeds31[1]'(by decide), liftSeeds5[7]'(by decide), liftSeeds33[20]'(by decide)]
theorem checked1210 : row1210.checked bank1210 = true := by decide +kernel

def row1211 : ShortRow := ⟨53286027791, [5], true, [5699770417824, 5707656364584, 5707697652272, 5707823481440, 5854288577282, 8053311832836], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (288, 4), (289, 1)]⟩
def bank1211 : Array TriangleSevenLiftSeed := #[liftSeeds21[21]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds4[26]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked1211 : row1211.checked bank1211 = true := by decide +kernel

def row1212 : ShortRow := ⟨53286027815, [5], true, [7193347826784, 7193349792928, 7195361092656, 7236129727528, 7193249399553, 7193249400066], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 3), (38, 3), (288, 4), (292, 3)]⟩
def bank1212 : Array TriangleSevenLiftSeed := #[liftSeeds21[22]'(by decide), liftSeeds4[12]'(by decide), liftSeeds4[14]'(by decide), liftSeeds21[29]'(by decide), liftSeeds9[23]'(by decide)]
theorem checked1212 : row1212.checked bank1212 = true := by decide +kernel

def row1213 : ShortRow := ⟨53286027823, [5], true, [5699770417824, 5707656364584, 5707697652272, 5707823481440, 5854288577282, 7193249399553, 8053311832836], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (288, 4)]⟩
def bank1213 : Array TriangleSevenLiftSeed := #[liftSeeds21[21]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds21[29]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked1213 : row1213.checked bank1213 = true := by decide +kernel

def row1214 : ShortRow := ⟨53286027831, [5], true, [7898793673888, 7906679620648, 7906720908336, 7906846737504, 4994226144001, 7193249400066, 8053311833348], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (288, 4)]⟩
def bank1214 : Array TriangleSevenLiftSeed := #[liftSeeds4[7]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds21[29]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked1214 : row1214.checked bank1214 = true := by decide +kernel

def row1215 : ShortRow := ⟨53286027855, [5], true, [5699770417824, 5707656364584, 5707697652272, 5707823481440, 5854288577282, 8053311832836], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (288, 4), (289, 1)]⟩
def bank1215 : Array TriangleSevenLiftSeed := #[liftSeeds21[21]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds4[26]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked1215 : row1215.checked bank1215 = true := by decide +kernel

def row1216 : ShortRow := ⟨53286028071, [5], true, [7193347826784, 7193349792928, 7195361092656, 7236129727528, 7193249399553, 7193249400066], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 3), (38, 3), (288, 4), (292, 3)]⟩
def bank1216 : Array TriangleSevenLiftSeed := #[liftSeeds21[22]'(by decide), liftSeeds4[12]'(by decide), liftSeeds4[14]'(by decide), liftSeeds21[29]'(by decide), liftSeeds9[23]'(by decide)]
theorem checked1216 : row1216.checked bank1216 = true := by decide +kernel

def row1217 : ShortRow := ⟨53286060559, [3], true, [5707656364584, 5707687084553, 5707687821848, 5709230826120, 7906710340618, 8008720524300], [], [(8, 0), (72, 1), (264, 2), (328, 1)]⟩
def bank1217 : Array TriangleSevenLiftSeed := #[liftSeeds31[2]'(by decide), liftSeeds6[0]'(by decide), liftSeeds33[22]'(by decide)]
theorem checked1217 : row1217.checked bank1217 = true := by decide +kernel

def row1218 : ShortRow := ⟨53286158887, [3], true, [5707687084553, 7235626411032, 7236129727528, 7613522715784, 7906710340618, 8008720524300], [], [(8, 0), (72, 1), (264, 2), (328, 2)]⟩
def bank1218 : Array TriangleSevenLiftSeed := #[liftSeeds31[3]'(by decide), liftSeeds6[1]'(by decide), liftSeeds33[20]'(by decide)]
theorem checked1218 : row1218.checked bank1218 = true := by decide +kernel

def row1219 : ShortRow := ⟨53287600655, [5], true, [5699770417824, 5707697652272, 5707823481440, 5707687084553, 5854288577282, 8008720646668, 8053311832836, 5723225260808, 5809697391114], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (288, 5), (289, 1)]⟩
def bank1219 : Array TriangleSevenLiftSeed := #[liftSeeds21[23]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds4[26]'(by decide), liftSeeds22[17]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked1219 : row1219.checked bank1219 = true := by decide +kernel

def row1220 : ShortRow := ⟨53287633423, [5], true, [5699770417824, 5707697652272, 5707823481440, 5707687084553, 5854288577282, 8008720646668, 8053311832836, 5723225260808, 5809697391114], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 0), (288, 4), (289, 1)]⟩
def bank1220 : Array TriangleSevenLiftSeed := #[liftSeeds21[19]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds4[26]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked1220 : row1220.checked bank1220 = true := by decide +kernel

def row1221 : ShortRow := ⟨53293892135, [5], true, [7193347826784, 7193349792928, 7195361092656, 5707687084553, 7193249400066, 8008720524300, 7193249399553, 7760109708552, 7906710340618], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 3), (38, 3), (40, 4), (288, 5), (292, 3)]⟩
def bank1221 : Array TriangleSevenLiftSeed := #[liftSeeds21[24]'(by decide), liftSeeds4[12]'(by decide), liftSeeds4[14]'(by decide), liftSeeds21[29]'(by decide), liftSeeds5[7]'(by decide), liftSeeds9[23]'(by decide)]
theorem checked1221 : row1221.checked bank1221 = true := by decide +kernel

def row1222 : ShortRow := ⟨53352612367, [3], true, [5707687084553, 5707687821848, 7906710340618, 8008722490380, 5699770417824, 5724936241984, 5707823481440, 5709333430976, 5725439558528], [], [(8, 0), (40, 1), (72, 2), (136, 3), (264, 4), (296, 5)]⟩
def bank1222 : Array TriangleSevenLiftSeed := #[liftSeeds18[13]'(by decide), liftSeeds22[19]'(by decide), liftSeeds6[0]'(by decide), liftSeeds32[17]'(by decide), liftSeeds9[18]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked1222 : row1222.checked bank1222 = true := by decide +kernel

def row1223 : ShortRow := ⟨53352612391, [3], true, [5707687084553, 7235628377112, 7906710340618, 8008722490380, 7193249523072, 7193347826784, 7193280980288, 7193286878400, 7193349792928], [], [(8, 0), (40, 1), (72, 2), (136, 3), (264, 4), (296, 1)]⟩
def bank1223 : Array TriangleSevenLiftSeed := #[liftSeeds18[14]'(by decide), liftSeeds5[7]'(by decide), liftSeeds6[1]'(by decide), liftSeeds32[16]'(by decide), liftSeeds33[20]'(by decide)]
theorem checked1223 : row1223.checked bank1223 = true := by decide +kernel

def row1224 : ShortRow := ⟨54896116247, [5], true, [7898793673888, 7906720908336, 7906846737504, 4994226144001, 7906710340618, 8053311833348, 7906710340105], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 5), (288, 6), (290, 2), (296, 7)]⟩
def bank1224 : Array TriangleSevenLiftSeed := #[liftSeeds4[9]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[30]'(by decide), liftSeeds5[11]'(by decide), liftSeeds31[29]'(by decide), liftSeeds0[10]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked1224 : row1224.checked bank1224 = true := by decide +kernel

def row1225 : ShortRow := ⟨54896116255, [5], true, [7898793673376, 7906720907824, 7906846736992, 4994226144001, 7906710340618, 8053311832836, 7906710340105, 5854288577282], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 5), (288, 6), (296, 7)]⟩
def bank1225 : Array TriangleSevenLiftSeed := #[liftSeeds21[25]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[30]'(by decide), liftSeeds5[11]'(by decide), liftSeeds31[29]'(by decide), liftSeeds9[22]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked1225 : row1225.checked bank1225 = true := by decide +kernel

def row1226 : ShortRow := ⟨55432987151, [5], true, [5699770417824, 5707697652272, 5707823481440, 5707687084553, 5854288577282, 8008720524300, 8053311832836, 7906710340618], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (288, 5), (289, 1), (296, 5)]⟩
def bank1226 : Array TriangleSevenLiftSeed := #[liftSeeds21[25]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds4[26]'(by decide), liftSeeds22[20]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked1226 : row1226.checked bank1226 = true := by decide +kernel

def row1227 : ShortRow := ⟨57043599895, [5], true, [4995867820577, 7898793673888, 7906720908336, 7906846737504, 8027045004324, 7906710340618], [], [(32, 0), (34, 1), (40, 2), (288, 3), (290, 1), (296, 4)]⟩
def bank1227 : Array TriangleSevenLiftSeed := #[liftSeeds4[10]'(by decide), liftSeeds21[28]'(by decide), liftSeeds5[9]'(by decide), liftSeeds0[10]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked1227 : row1227.checked bank1227 = true := by decide +kernel

def row1228 : ShortRow := ⟨57043599903, [5], true, [4995867820577, 5828021748258, 7898793673376, 7906720907824, 7906846736992, 8027045003812], [], [(32, 0), (40, 1), (288, 2), (296, 3)]⟩
def bank1228 : Array TriangleSevenLiftSeed := #[liftSeeds21[26]'(by decide), liftSeeds5[9]'(by decide), liftSeeds9[22]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked1228 : row1228.checked bank1228 = true := by decide +kernel

def row1229 : ShortRow := ⟨57043603991, [5], true, [4995867820577, 7898793673888, 7906720908336, 7906846737504, 8027045004324, 7906710340618], [], [(32, 0), (34, 1), (40, 2), (288, 3), (290, 1), (296, 4)]⟩
def bank1229 : Array TriangleSevenLiftSeed := #[liftSeeds4[10]'(by decide), liftSeeds21[28]'(by decide), liftSeeds5[9]'(by decide), liftSeeds0[10]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked1229 : row1229.checked bank1229 = true := by decide +kernel

def row1230 : ShortRow := ⟨57043603999, [5], true, [4995867820577, 5828021748258, 7898793673376, 7906720907824, 7906846736992, 8027045003812], [], [(32, 0), (40, 1), (288, 2), (296, 3)]⟩
def bank1230 : Array TriangleSevenLiftSeed := #[liftSeeds21[26]'(by decide), liftSeeds5[9]'(by decide), liftSeeds9[22]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked1230 : row1230.checked bank1230 = true := by decide +kernel

def row1231 : ShortRow := ⟨57580470799, [5], true, [5699770417824, 5707697652272, 5707823481440, 5828021748258, 8027045003812, 5707687084553], [], [(32, 0), (33, 1), (40, 0), (288, 2), (289, 1), (296, 2)]⟩
def bank1231 : Array TriangleSevenLiftSeed := #[liftSeeds21[26]'(by decide), liftSeeds21[27]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked1231 : row1231.checked bank1231 = true := by decide +kernel

def row1232 : ShortRow := ⟨61338567191, [0], true, [4994226144001, 4994291024513, 4994292990529, 7906710340105, 7906720908336], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 4), (21, 5), (33, 6), (35, 6), (37, 6)]⟩
def bank1232 : Array TriangleSevenLiftSeed := #[liftSeeds0[31]'(by decide), liftSeeds13[26]'(by decide), liftSeeds16[3]'(by decide), liftSeeds2[28]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide)]
theorem checked1232 : row1232.checked bank1232 = true := by decide +kernel

def row1233 : ShortRow := ⟨61338567199, [8], true, [4994226144001, 5854288577282, 7924462814080, 8053311832836, 7906711077400, 7906720907824], [864], [(256, 0), (264, 1), (272, 2), (288, 3), (296, 1), (320, 0), (328, 1), (336, 2)]⟩
def bank1233 : Array TriangleSevenLiftSeed := #[liftSeeds26[19]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked1233 : row1233.checked bank1233 = true := by decide +kernel

def row1234 : ShortRow := ⟨61338569239, [7], true, [4994291024513, 7889608148112, 7898789495944, 7898793673888, 7908356687040, 7924462814592, 8045258769540], [], [(128, 0), (130, 1)]⟩
def bank1234 : Array TriangleSevenLiftSeed := #[liftSeeds6[24]'(by decide), liftSeeds7[13]'(by decide)]
theorem checked1234 : row1234.checked bank1234 = true := by decide +kernel

def row1235 : ShortRow := ⟨61338571287, [0], true, [4994226144001, 4994291024513, 4994292990529, 7906710340105, 7906720908336], [519], [(1, 0), (3, 0), (5, 0), (17, 1), (19, 2), (21, 3), (33, 4), (35, 4), (37, 4)]⟩
def bank1235 : Array TriangleSevenLiftSeed := #[liftSeeds11[0]'(by decide), liftSeeds2[14]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide)]
theorem checked1235 : row1235.checked bank1235 = true := by decide +kernel

def row1236 : ShortRow := ⟨61338575383, [7], true, [4994291024513, 7889608148112, 7898793673888, 7908356687040, 7924462814592, 8045258769540, 7906710340618], [], [(128, 0), (130, 1), (136, 2)]⟩
def bank1236 : Array TriangleSevenLiftSeed := #[liftSeeds24[13]'(by decide), liftSeeds7[15]'(by decide), liftSeeds32[13]'(by decide)]
theorem checked1236 : row1236.checked bank1236 = true := by decide +kernel

def row1237 : ShortRow := ⟨61338698263, [0, 2, 3, 4, 7], false, [4994226144001, 7889608148112, 7906710340618, 8036199072836, 7898793673888, 7906720908336, 4994292990529, 8053311833348, 7906710340105, 7908356687040, 7906711077912, 8045258769540, 7924462814592, 4994291024513, 7633042572576, 7906846737504], [519], [(3, 0), (5, 1), (6, 2), (12, 3), (17, 4), (18, 5), (19, 6), (20, 7), (21, 8), (22, 9), (33, 10), (35, 10), (36, 11), (37, 10), (38, 12), (40, 13), (44, 14), (72, 15), (80, 16), (82, 17), (130, 18), (136, 19), (264, 20), (272, 21), (274, 21), (328, 20), (336, 21), (338, 21)]⟩
def bank1237 : Array TriangleSevenLiftSeed := #[liftSeeds13[24]'(by decide), liftSeeds16[0]'(by decide), liftSeeds16[29]'(by decide), liftSeeds1[19]'(by decide), liftSeeds2[17]'(by decide), liftSeeds3[2]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[20]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds4[30]'(by decide), liftSeeds21[28]'(by decide), liftSeeds5[2]'(by decide), liftSeeds31[29]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[9]'(by decide), liftSeeds6[16]'(by decide), liftSeeds7[16]'(by decide), liftSeeds32[13]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide)]
theorem checked1237 : row1237.checked bank1237 = true := by decide +kernel

def row1238 : ShortRow := ⟨61875438095, [1], true, [5837175816770, 5846235513474, 5854288577282, 7906710340618, 5707697652272], [519], [(2, 0), (3, 1), (6, 0), (18, 2), (19, 2), (22, 2), (34, 3), (35, 4), (38, 3)]⟩
def bank1238 : Array TriangleSevenLiftSeed := #[liftSeeds11[24]'(by decide), liftSeeds13[25]'(by decide), liftSeeds3[8]'(by decide), liftSeeds4[13]'(by decide), liftSeeds21[27]'(by decide)]
theorem checked1238 : row1238.checked bank1238 = true := by decide +kernel

def row1239 : ShortRow := ⟨61875438119, [1], true, [7193249400066, 7193314280578, 7193316246594, 7906710340618, 7195361092656], [519], [(2, 0), (3, 0), (6, 0), (18, 1), (19, 2), (22, 1), (34, 3), (35, 4), (38, 5)]⟩
def bank1239 : Array TriangleSevenLiftSeed := #[liftSeeds11[25]'(by decide), liftSeeds3[9]'(by decide), liftSeeds2[25]'(by decide), liftSeeds4[14]'(by decide), liftSeeds4[12]'(by decide), liftSeeds21[29]'(by decide)]
theorem checked1239 : row1239.checked bank1239 = true := by decide +kernel

def row1240 : ShortRow := ⟨61875439119, [7], true, [5690584892048, 5699766239880, 5699770417824, 5709333430976, 5725439558528, 5846235513474, 8045258769028], [], [(128, 0), (129, 0)]⟩
def bank1240 : Array TriangleSevenLiftSeed := #[liftSeeds24[11]'(by decide)]
theorem checked1240 : row1240.checked bank1240 = true := by decide +kernel

def row1241 : ShortRow := ⟨61875442215, [7], true, [7193249523072, 7193253455040, 7193314280065, 7193314280578, 7193349792928, 7195427939472, 7467153958024], [], [(128, 0), (132, 0)]⟩
def bank1241 : Array TriangleSevenLiftSeed := #[liftSeeds24[12]'(by decide)]
theorem checked1241 : row1241.checked bank1241 = true := by decide +kernel

def row1242 : ShortRow := ⟨61875446287, [4], true, [5690584892048, 5707685118481, 5707687821848, 5707697652272, 5707821515344, 7906708374546, 8016773587988], [], [(16, 0), (272, 1)]⟩
def bank1242 : Array TriangleSevenLiftSeed := #[liftSeeds31[10]'(by decide), liftSeeds33[1]'(by decide)]
theorem checked1242 : row1242.checked bank1242 = true := by decide +kernel

def row1243 : ShortRow := ⟨61875446311, [4], true, [5707685118481, 7195361092656, 7195427939472, 7201400890448, 7235626411032, 7906708374546, 8016773587988], [], [(16, 0), (272, 1)]⟩
def bank1243 : Array TriangleSevenLiftSeed := #[liftSeeds31[11]'(by decide), liftSeeds33[2]'(by decide)]
theorem checked1243 : row1243.checked bank1243 = true := by decide +kernel

def row1244 : ShortRow := ⟨35569027863, [7], true, [7908289840272, 7908356687040, 7924462814592, 7906643493409, 7906710340618, 7906643493922, 7906710340105], [519], [(128, 0), (129, 1), (130, 2), (131, 3), (132, 0), (133, 4), (134, 5), (136, 6), (140, 6), (160, 7), (164, 7), (168, 6), (172, 6)]⟩
def bank1244 : Array TriangleSevenLiftSeed := #[liftSeeds6[21]'(by decide), liftSeeds6[29]'(by decide), liftSeeds7[13]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds32[13]'(by decide), liftSeeds25[10]'(by decide)]
theorem checked1244 : row1244.checked bank1244 = true := by decide +kernel

def row1245 : ShortRow := ⟨35569033751, [0], true, [4994226144001, 7906643493409, 7906708374033, 7906710340105, 7908356687040], [519], [(1, 0), (3, 1), (5, 2), (65, 3), (67, 3), (69, 3), (129, 4), (131, 5), (133, 6)]⟩
def bank1245 : Array TriangleSevenLiftSeed := #[liftSeeds0[11]'(by decide), liftSeeds12[9]'(by decide), liftSeeds14[15]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[31]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide)]
theorem checked1245 : row1245.checked bank1245 = true := by decide +kernel

def row1246 : ShortRow := ⟨35569033759, [0], true, [4994226144001, 7906643493409, 7906708374033, 7906710340105, 7908356686528], [519], [(1, 0), (3, 1), (5, 2), (65, 3), (67, 3), (69, 3), (129, 4), (131, 5), (133, 6)]⟩
def bank1246 : Array TriangleSevenLiftSeed := #[liftSeeds10[7]'(by decide), liftSeeds12[9]'(by decide), liftSeeds14[15]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[25]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide)]
theorem checked1246 : row1246.checked bank1246 = true := by decide +kernel

def row1247 : ShortRow := ⟨35569033783, [1], true, [7193249400066, 7906643493922, 7906708374546, 7906710340618, 7908356687040], [519], [(2, 0), (3, 1), (6, 0), (66, 2), (67, 3), (70, 4), (130, 5), (131, 6), (134, 7)]⟩
def bank1247 : Array TriangleSevenLiftSeed := #[liftSeeds11[2]'(by decide), liftSeeds12[9]'(by decide), liftSeeds5[17]'(by decide), liftSeeds0[3]'(by decide), liftSeeds23[8]'(by decide), liftSeeds7[11]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[7]'(by decide)]
theorem checked1247 : row1247.checked bank1247 = true := by decide +kernel

def row1248 : ShortRow := ⟨35569035799, [0, 2, 4, 6, 7], false, [5268030309121, 7906708374546, 7906842559560, 7906643493409, 7924462814592, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906643493922, 7906708374033, 7906711077912, 7906710340618, 7906844771408, 7906846737504, 7908289840272], [519], [(3, 0), (5, 1), (6, 2), (12, 3), (20, 4), (36, 5), (44, 6), (65, 7), (66, 8), (67, 7), (68, 9), (69, 7), (70, 9), (129, 10), (130, 11), (131, 12), (132, 13), (133, 14), (134, 15), (136, 16), (140, 16), (160, 17), (164, 17), (168, 16), (172, 16), (272, 18), (320, 19), (322, 20)]⟩
def bank1248 : Array TriangleSevenLiftSeed := #[liftSeeds12[9]'(by decide), liftSeeds14[15]'(by decide), liftSeeds16[7]'(by decide), liftSeeds31[4]'(by decide), liftSeeds3[16]'(by decide), liftSeeds4[21]'(by decide), liftSeeds31[29]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[21]'(by decide), liftSeeds23[8]'(by decide), liftSeeds6[29]'(by decide), liftSeeds7[13]'(by decide), liftSeeds7[25]'(by decide), liftSeeds7[27]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds32[13]'(by decide), liftSeeds25[10]'(by decide), liftSeeds32[30]'(by decide), liftSeeds9[28]'(by decide), liftSeeds9[6]'(by decide)]
theorem checked1248 : row1248.checked bank1248 = true := by decide +kernel

def row1249 : ShortRow := ⟨35569091095, [0, 2, 3, 5, 7], false, [4994226144001, 7906643493922, 7906711077912, 7908356687040, 8053311833348, 7906643493409, 7906710340618, 7908289840272, 7906846737504, 7908254082184, 7906710340105, 7906720908336, 7908320928928, 7924462814592], [519], [(3, 0), (5, 1), (6, 2), (12, 3), (17, 4), (19, 5), (20, 6), (21, 7), (22, 8), (36, 9), (40, 10), (44, 9), (65, 11), (67, 11), (68, 12), (69, 11), (70, 12), (72, 13), (76, 12), (81, 11), (83, 11), (84, 12), (85, 11), (86, 12), (129, 14), (130, 15), (131, 16), (132, 17), (133, 18), (134, 19), (264, 20), (288, 21), (296, 20), (328, 20)]⟩
def bank1249 : Array TriangleSevenLiftSeed := #[liftSeeds12[10]'(by decide), liftSeeds14[16]'(by decide), liftSeeds16[12]'(by decide), liftSeeds1[18]'(by decide), liftSeeds2[16]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[19]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds4[19]'(by decide), liftSeeds22[10]'(by decide), liftSeeds0[3]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds7[0]'(by decide), liftSeeds7[17]'(by decide), liftSeeds7[25]'(by decide), liftSeeds7[29]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked1249 : row1249.checked bank1249 = true := by decide +kernel

def row1250 : ShortRow := ⟨35569093143, [0, 3, 5, 7, 8], false, [5268030309121, 7906643493922, 7906711077912, 7908356687040, 8053311833348, 7906643493409, 7906710340618, 7908289840272, 7906846737504, 7908254082184, 7906842559560, 7906720908336, 7908320928928, 7906710340105, 7924462814592], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (19, 4), (21, 5), (36, 6), (40, 7), (44, 6), (65, 8), (67, 8), (69, 8), (81, 8), (83, 8), (85, 8), (129, 9), (130, 10), (131, 11), (132, 12), (133, 13), (134, 14), (258, 15), (264, 16), (272, 17), (274, 17), (288, 18), (296, 16), (320, 19), (322, 15), (336, 17), (338, 17)]⟩
def bank1250 : Array TriangleSevenLiftSeed := #[liftSeeds12[10]'(by decide), liftSeeds14[16]'(by decide), liftSeeds1[18]'(by decide), liftSeeds2[13]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds4[19]'(by decide), liftSeeds22[6]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[29]'(by decide), liftSeeds7[13]'(by decide), liftSeeds7[25]'(by decide), liftSeeds7[29]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds9[6]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds0[10]'(by decide), liftSeeds9[28]'(by decide)]
theorem checked1250 : row1250.checked bank1250 = true := by decide +kernel

def row1251 : ShortRow := ⟨35569099287, [0], true, [4994226144001, 7906643493409, 7906708374033, 7906710340105, 7908356687040], [519], [(1, 0), (3, 1), (5, 2), (65, 3), (67, 3), (69, 3), (129, 4), (131, 5), (133, 6)]⟩
def bank1251 : Array TriangleSevenLiftSeed := #[liftSeeds10[8]'(by decide), liftSeeds12[9]'(by decide), liftSeeds14[15]'(by decide), liftSeeds0[3]'(by decide), liftSeeds7[0]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide)]
theorem checked1251 : row1251.checked bank1251 = true := by decide +kernel

def row1252 : ShortRow := ⟨35569156631, [4], true, [7906711077912, 7906720908336, 7908289840272, 4994226144001, 8053311833348], [519], [(16, 0), (17, 1), (18, 2), (19, 3), (20, 4), (21, 5), (22, 6), (80, 7), (81, 8), (82, 9), (83, 8), (84, 10), (85, 8), (86, 10), (272, 11), (274, 11), (336, 11), (338, 11)]⟩
def bank1252 : Array TriangleSevenLiftSeed := #[liftSeeds1[30]'(by decide), liftSeeds2[17]'(by decide), liftSeeds3[2]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[20]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[9]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[16]'(by decide), liftSeeds23[8]'(by decide), liftSeeds32[30]'(by decide)]
theorem checked1252 : row1252.checked bank1252 = true := by decide +kernel

def row1253 : ShortRow := ⟨35569156639, [4], true, [7906711077400, 7906720907824, 7908289839760, 4994226144001, 5854288577282, 8053311832836], [519], [(16, 0), (17, 1), (18, 2), (19, 3), (20, 4), (21, 5), (22, 6), (80, 7), (81, 8), (82, 9), (83, 8), (84, 10), (85, 8), (86, 10), (272, 11), (336, 11)]⟩
def bank1253 : Array TriangleSevenLiftSeed := #[liftSeeds1[30]'(by decide), liftSeeds2[17]'(by decide), liftSeeds3[2]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[20]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[9]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[16]'(by decide), liftSeeds23[8]'(by decide), liftSeeds32[30]'(by decide)]
theorem checked1253 : row1253.checked bank1253 = true := by decide +kernel

def row1254 : ShortRow := ⟨35569156663, [4], true, [7906711077912, 7906720908336, 7908289840272, 4994226144001, 7193249400066, 8053311833348], [519], [(16, 0), (17, 1), (18, 2), (19, 3), (20, 4), (21, 5), (22, 6), (80, 7), (81, 8), (82, 9), (83, 8), (84, 10), (85, 8), (86, 10), (272, 11), (336, 11)]⟩
def bank1254 : Array TriangleSevenLiftSeed := #[liftSeeds1[30]'(by decide), liftSeeds2[17]'(by decide), liftSeeds3[2]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[20]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[2]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[16]'(by decide), liftSeeds23[8]'(by decide), liftSeeds32[30]'(by decide)]
theorem checked1254 : row1254.checked bank1254 = true := by decide +kernel

def row1255 : ShortRow := ⟨35569156887, [7], true, [7908289840272, 7908356687040, 7924462814592, 7906643493409, 7906710340618, 7906643493922, 7906710340105], [519], [(128, 0), (129, 1), (130, 2), (131, 3), (132, 0), (133, 4), (134, 5), (136, 6), (140, 6), (160, 7), (164, 7), (168, 6), (172, 6)]⟩
def bank1255 : Array TriangleSevenLiftSeed := #[liftSeeds6[21]'(by decide), liftSeeds7[1]'(by decide), liftSeeds7[16]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds32[13]'(by decide), liftSeeds8[21]'(by decide)]
theorem checked1255 : row1255.checked bank1255 = true := by decide +kernel

def row1256 : ShortRow := ⟨35569156895, [3], true, [7339850892040, 7906710340105, 7906710340618, 7906711077400, 7906846736992, 7908356686528], [], [(8, 0), (12, 1), (40, 2), (44, 3), (72, 4), (76, 5), (136, 6), (140, 6), (168, 6), (172, 6)]⟩
def bank1256 : Array TriangleSevenLiftSeed := #[liftSeeds30[5]'(by decide), liftSeeds1[19]'(by decide), liftSeeds5[2]'(by decide), liftSeeds31[29]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide), liftSeeds32[13]'(by decide)]
theorem checked1256 : row1256.checked bank1256 = true := by decide +kernel

def row1257 : ShortRow := ⟨35569156919, [3], true, [7339850892552, 7906710340105, 7906710340618, 7906711077912, 7906846737504, 7908356687040], [588], [(8, 0), (12, 1), (40, 2), (44, 3), (72, 4), (136, 5), (140, 5), (168, 5), (172, 5)]⟩
def bank1257 : Array TriangleSevenLiftSeed := #[liftSeeds16[31]'(by decide), liftSeeds1[19]'(by decide), liftSeeds5[2]'(by decide), liftSeeds31[29]'(by decide), liftSeeds0[5]'(by decide), liftSeeds32[13]'(by decide)]
theorem checked1257 : row1257.checked bank1257 = true := by decide +kernel

def row1258 : ShortRow := ⟨35569158679, [7], true, [7908289840272, 7908356687040, 7924462814592, 7906643493409, 7906710340618, 7906643493922, 7906710340105], [519], [(128, 0), (129, 1), (130, 2), (131, 3), (132, 4), (133, 5), (134, 6), (136, 7), (140, 7), (160, 8), (164, 8), (168, 7), (172, 7)]⟩
def bank1258 : Array TriangleSevenLiftSeed := #[liftSeeds23[30]'(by decide), liftSeeds7[1]'(by decide), liftSeeds7[16]'(by decide), liftSeeds7[25]'(by decide), liftSeeds7[27]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds32[13]'(by decide), liftSeeds8[21]'(by decide)]
theorem checked1258 : row1258.checked bank1258 = true := by decide +kernel

def row1259 : ShortRow := ⟨35569158935, [7], true, [7908289840272, 7908356687040, 7924462814592, 7906643493409, 7906710340618, 7906643493922, 7906710340105], [519], [(128, 0), (129, 1), (130, 2), (131, 3), (132, 0), (133, 4), (134, 5), (136, 6), (140, 6), (160, 7), (164, 7), (168, 6), (172, 6)]⟩
def bank1259 : Array TriangleSevenLiftSeed := #[liftSeeds6[21]'(by decide), liftSeeds7[1]'(by decide), liftSeeds7[16]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds32[13]'(by decide), liftSeeds8[21]'(by decide)]
theorem checked1259 : row1259.checked bank1259 = true := by decide +kernel

def row1260 : ShortRow := ⟨35569222167, [7], true, [7908254082184, 7908289840272, 7908320928928, 7908356687040, 7924462814592], [519], [(128, 0), (129, 1), (130, 2), (131, 3), (132, 4), (133, 5), (134, 6)]⟩
def bank1260 : Array TriangleSevenLiftSeed := #[liftSeeds24[0]'(by decide), liftSeeds7[1]'(by decide), liftSeeds7[16]'(by decide), liftSeeds7[25]'(by decide), liftSeeds7[29]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide)]
theorem checked1260 : row1260.checked bank1260 = true := by decide +kernel

def row1261 : ShortRow := ⟨35569224215, [3], true, [7633038394632, 7906710340105, 7906710340618, 7906711077912, 7906842559560, 7908254082184], [], [(8, 0), (12, 1), (40, 2), (44, 3)]⟩
def bank1261 : Array TriangleSevenLiftSeed := #[liftSeeds30[6]'(by decide), liftSeeds1[18]'(by decide), liftSeeds5[2]'(by decide), liftSeeds4[19]'(by decide)]
theorem checked1261 : row1261.checked bank1261 = true := by decide +kernel

def row1262 : ShortRow := ⟨35569224471, [3], true, [7339850892552, 7906710340105, 7906710340618, 7906711077912, 7906842559560, 7908254082184], [], [(8, 0), (12, 1), (40, 2), (44, 3)]⟩
def bank1262 : Array TriangleSevenLiftSeed := #[liftSeeds30[6]'(by decide), liftSeeds1[18]'(by decide), liftSeeds5[2]'(by decide), liftSeeds4[19]'(by decide)]
theorem checked1262 : row1262.checked bank1262 = true := by decide +kernel

def row1263 : ShortRow := ⟨35569287703, [0, 3, 5, 7, 8], false, [4994226144001, 7906679620648, 7908356687040, 7906710340618, 7906720908336, 8053311833348, 7906711077912, 7906846737504, 7908325229728, 7906710340105, 7924462814592], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (19, 4), (21, 5), (33, 6), (34, 7), (35, 6), (36, 8), (37, 6), (38, 7), (65, 9), (67, 9), (69, 9), (72, 10), (76, 11), (81, 9), (83, 9), (85, 9), (129, 12), (130, 13), (131, 14), (132, 15), (133, 16), (134, 17), (136, 18), (140, 18), (144, 19), (145, 19), (146, 19), (147, 19), (148, 19), (149, 19), (150, 19), (258, 20), (264, 21), (272, 22), (274, 22), (288, 23), (290, 7), (320, 24), (322, 20), (328, 21), (336, 22), (338, 22)]⟩
def bank1263 : Array TriangleSevenLiftSeed := #[liftSeeds1[2]'(by decide), liftSeeds1[5]'(by decide), liftSeeds1[21]'(by decide), liftSeeds2[19]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[22]'(by decide), liftSeeds0[3]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide), liftSeeds7[3]'(by decide), liftSeeds7[18]'(by decide), liftSeeds7[25]'(by decide), liftSeeds7[31]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds9[11]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds0[10]'(by decide), liftSeeds10[0]'(by decide)]
theorem checked1263 : row1263.checked bank1263 = true := by decide +kernel

def row1264 : ShortRow := ⟨35569287711, [0, 3, 5, 7, 8], false, [4994226144001, 7906679620136, 7908356686528, 5854288577282, 7906711077400, 7906720907824, 8053311832836, 7906710340105, 7906846736992, 7908325229216, 7906710340618, 7924462814080], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (19, 4), (21, 5), (33, 6), (34, 7), (35, 6), (36, 8), (37, 6), (38, 7), (65, 9), (67, 9), (69, 9), (72, 10), (76, 11), (81, 9), (83, 9), (85, 9), (129, 12), (130, 13), (131, 14), (132, 15), (133, 16), (134, 17), (136, 18), (140, 18), (144, 19), (145, 19), (146, 19), (147, 19), (148, 19), (149, 19), (150, 19), (264, 20), (272, 21), (288, 22), (320, 23), (328, 20), (336, 21)]⟩
def bank1264 : Array TriangleSevenLiftSeed := #[liftSeeds1[2]'(by decide), liftSeeds1[5]'(by decide), liftSeeds1[21]'(by decide), liftSeeds2[19]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[22]'(by decide), liftSeeds0[3]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide), liftSeeds7[3]'(by decide), liftSeeds7[10]'(by decide), liftSeeds7[25]'(by decide), liftSeeds7[31]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds9[22]'(by decide), liftSeeds10[0]'(by decide)]
theorem checked1264 : row1264.checked bank1264 = true := by decide +kernel

def row1265 : ShortRow := ⟨35569287735, [0, 3, 5, 6, 8], false, [4994226144001, 7906679620648, 7908356687040, 7193249400066, 7906711077912, 7906720908336, 8053311833348, 7906710340105, 7906846737504, 7908325229728, 7906710340618, 7924462814592], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (19, 4), (21, 5), (33, 6), (34, 7), (35, 6), (36, 8), (37, 6), (38, 7), (65, 9), (66, 10), (67, 9), (68, 11), (69, 9), (70, 11), (72, 12), (76, 11), (80, 13), (81, 9), (82, 14), (83, 9), (84, 11), (85, 9), (86, 11), (129, 15), (131, 16), (133, 17), (136, 18), (140, 18), (145, 19), (147, 19), (149, 19), (264, 20), (272, 21), (288, 22), (320, 23), (328, 20), (336, 21)]⟩
def bank1265 : Array TriangleSevenLiftSeed := #[liftSeeds1[2]'(by decide), liftSeeds1[5]'(by decide), liftSeeds1[21]'(by decide), liftSeeds2[19]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[22]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[17]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[2]'(by decide), liftSeeds6[16]'(by decide), liftSeeds7[3]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds0[10]'(by decide), liftSeeds9[24]'(by decide)]
theorem checked1265 : row1265.checked bank1265 = true := by decide +kernel

def row1266 : ShortRow := ⟨35569287831, [0], true, [4994226144001, 7906710340105, 7906720908336, 7908356687040, 7906846737504, 7908325229728], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 4), (21, 5), (33, 6), (35, 6), (37, 6), (65, 7), (67, 7), (69, 7), (81, 7), (83, 7), (85, 7), (129, 8), (131, 9), (133, 10), (145, 11), (147, 11), (149, 11)]⟩
def bank1266 : Array TriangleSevenLiftSeed := #[liftSeeds0[12]'(by decide), liftSeeds1[2]'(by decide), liftSeeds1[5]'(by decide), liftSeeds2[19]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds0[3]'(by decide), liftSeeds7[3]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked1266 : row1266.checked bank1266 = true := by decide +kernel

def row1267 : ShortRow := ⟨35569287863, [5], true, [7906679620648, 7906720908336, 7906846737504, 7908325229728, 4994226144001, 7193249400066, 8053311833348], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (288, 4)]⟩
def bank1267 : Array TriangleSevenLiftSeed := #[liftSeeds20[6]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[22]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked1267 : row1267.checked bank1267 = true := by decide +kernel

def row1268 : ShortRow := ⟨35569287959, [0, 3, 5, 6, 8], false, [4994226144001, 7906679620648, 7908356687040, 7906710340618, 7906720908336, 8053311833348, 7906711077912, 7906846737504, 7908325229728, 7906710340105, 7924462814592, 7339850892552], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (19, 4), (21, 5), (33, 6), (34, 7), (35, 6), (36, 8), (37, 6), (38, 7), (65, 9), (66, 10), (67, 9), (68, 11), (69, 9), (70, 11), (72, 12), (76, 11), (80, 13), (81, 9), (82, 14), (83, 9), (84, 11), (85, 9), (86, 11), (129, 15), (131, 16), (133, 17), (136, 18), (140, 18), (145, 19), (147, 19), (149, 19), (258, 20), (272, 21), (274, 21), (288, 22), (290, 7), (320, 23), (322, 23), (336, 21), (338, 21)]⟩
def bank1268 : Array TriangleSevenLiftSeed := #[liftSeeds1[2]'(by decide), liftSeeds1[5]'(by decide), liftSeeds1[21]'(by decide), liftSeeds2[19]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[22]'(by decide), liftSeeds0[3]'(by decide), liftSeeds23[5]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[4]'(by decide), liftSeeds6[16]'(by decide), liftSeeds7[3]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds9[11]'(by decide), liftSeeds32[30]'(by decide), liftSeeds0[10]'(by decide), liftSeeds9[26]'(by decide)]
theorem checked1268 : row1268.checked bank1268 = true := by decide +kernel

def row1269 : ShortRow := ⟨35569287967, [0, 3, 5, 7, 8], false, [4994226144001, 7906679620136, 7908356686528, 5854288577282, 7906711077400, 7906720907824, 8053311832836, 7906710340105, 7906846736992, 7908325229216, 7906710340618, 7339850892040, 7924462814080], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (19, 4), (21, 5), (33, 6), (34, 7), (35, 6), (36, 8), (37, 6), (38, 7), (65, 9), (67, 9), (69, 9), (72, 10), (76, 11), (81, 9), (83, 9), (85, 9), (129, 12), (130, 13), (131, 14), (132, 15), (133, 16), (134, 17), (136, 18), (140, 18), (144, 19), (145, 19), (146, 19), (147, 19), (148, 19), (149, 19), (150, 19), (272, 20), (288, 21), (320, 22), (336, 20)]⟩
def bank1269 : Array TriangleSevenLiftSeed := #[liftSeeds1[2]'(by decide), liftSeeds1[5]'(by decide), liftSeeds1[21]'(by decide), liftSeeds2[19]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[22]'(by decide), liftSeeds0[3]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide), liftSeeds7[3]'(by decide), liftSeeds7[10]'(by decide), liftSeeds7[25]'(by decide), liftSeeds7[31]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds32[30]'(by decide), liftSeeds9[22]'(by decide), liftSeeds9[26]'(by decide)]
theorem checked1269 : row1269.checked bank1269 = true := by decide +kernel

def row1270 : ShortRow := ⟨35569287991, [0, 3, 5, 6, 8], false, [4994226144001, 7906679620648, 7908356687040, 7193249400066, 7906711077912, 7906720908336, 8053311833348, 7906710340105, 7906846737504, 7908325229728, 7906710340618, 7339850892552, 7924462814592], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (19, 4), (21, 5), (33, 6), (34, 7), (35, 6), (36, 8), (37, 6), (38, 7), (65, 9), (66, 10), (67, 9), (68, 11), (69, 9), (70, 11), (72, 12), (76, 11), (80, 13), (81, 9), (82, 14), (83, 9), (84, 11), (85, 9), (86, 11), (129, 15), (131, 16), (133, 17), (136, 18), (140, 18), (145, 19), (147, 19), (149, 19), (272, 20), (288, 21), (320, 22), (336, 20)]⟩
def bank1270 : Array TriangleSevenLiftSeed := #[liftSeeds1[2]'(by decide), liftSeeds1[5]'(by decide), liftSeeds1[21]'(by decide), liftSeeds2[19]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[22]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[17]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[2]'(by decide), liftSeeds6[16]'(by decide), liftSeeds7[3]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds32[30]'(by decide), liftSeeds0[10]'(by decide), liftSeeds9[24]'(by decide)]
theorem checked1270 : row1270.checked bank1270 = true := by decide +kernel

def row1271 : ShortRow := ⟨35569288087, [5], true, [7906679620648, 7906720908336, 7906846737504, 7908325229728, 4994226144001, 8053311833348], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (288, 4), (290, 2)]⟩
def bank1271 : Array TriangleSevenLiftSeed := #[liftSeeds20[7]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[22]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked1271 : row1271.checked bank1271 = true := by decide +kernel

def row1272 : ShortRow := ⟨35569289751, [8], true, [4994226144001, 7924462814592, 8053311833348, 7906679620648, 7906710340618, 7906720908336, 7906711077912, 7906846737504, 7906842559560], [], [(256, 0), (258, 1), (264, 2), (272, 3), (274, 3), (288, 4), (290, 5), (320, 6), (322, 1), (336, 3), (338, 3)]⟩
def bank1272 : Array TriangleSevenLiftSeed := #[liftSeeds8[29]'(by decide), liftSeeds9[6]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide), liftSeeds9[28]'(by decide)]
theorem checked1272 : row1272.checked bank1272 = true := by decide +kernel

def row1273 : ShortRow := ⟨35569289879, [8], true, [4994226144001, 7924462814592, 8053311833348, 7906679620648, 7906710340618, 7906720908336, 7906711077912, 7906846737504, 7906842559560], [], [(256, 0), (258, 1), (264, 2), (272, 3), (274, 3), (288, 4), (290, 5), (320, 6), (322, 1), (336, 3), (338, 3)]⟩
def bank1273 : Array TriangleSevenLiftSeed := #[liftSeeds8[29]'(by decide), liftSeeds9[6]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide), liftSeeds9[25]'(by decide)]
theorem checked1273 : row1273.checked bank1273 = true := by decide +kernel

def row1274 : ShortRow := ⟨35569290007, [5], true, [7906679620648, 7906720908336, 7906846737504, 7908325229728, 4994226144001, 8053311833348], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (288, 4), (290, 2)]⟩
def bank1274 : Array TriangleSevenLiftSeed := #[liftSeeds20[8]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[22]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked1274 : row1274.checked bank1274 = true := by decide +kernel

def row1275 : ShortRow := ⟨35569290135, [5], true, [7906679620648, 7906720908336, 7906846737504, 7908325229728, 4994226144001, 8053311833348], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (288, 4), (290, 2)]⟩
def bank1275 : Array TriangleSevenLiftSeed := #[liftSeeds20[7]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[22]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked1275 : row1275.checked bank1275 = true := by decide +kernel

def row1276 : ShortRow := ⟨35569353231, [3], true, [7906679620136, 7906710340105, 7906710340618, 7906711077400, 7908254082184, 8053311832836], [], [(8, 0), (12, 0), (72, 1), (76, 2), (264, 3), (328, 1)]⟩
def bank1276 : Array TriangleSevenLiftSeed := #[liftSeeds1[7]'(by decide), liftSeeds6[0]'(by decide), liftSeeds23[9]'(by decide), liftSeeds9[18]'(by decide)]
theorem checked1276 : row1276.checked bank1276 = true := by decide +kernel

def row1277 : ShortRow := ⟨35569353239, [0, 3, 5, 7, 8], false, [4994226144001, 7906679620648, 7908356687040, 7906710340618, 7906720908336, 8053311833348, 7906711077912, 7906846737504, 7908325229728, 7906710340105, 7924462814592, 7908254082184], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (19, 4), (21, 5), (33, 6), (34, 7), (35, 6), (36, 8), (37, 6), (38, 7), (65, 9), (67, 9), (69, 9), (72, 10), (76, 11), (81, 9), (83, 9), (85, 9), (129, 12), (130, 13), (131, 14), (132, 15), (133, 16), (134, 17), (144, 18), (145, 18), (146, 18), (147, 18), (148, 18), (149, 18), (150, 18), (258, 19), (264, 20), (272, 21), (274, 21), (288, 22), (290, 7), (320, 23), (322, 19), (328, 20), (336, 21), (338, 21)]⟩
def bank1277 : Array TriangleSevenLiftSeed := #[liftSeeds1[2]'(by decide), liftSeeds1[5]'(by decide), liftSeeds1[18]'(by decide), liftSeeds2[19]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds0[3]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide), liftSeeds7[3]'(by decide), liftSeeds7[18]'(by decide), liftSeeds7[25]'(by decide), liftSeeds7[29]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds0[7]'(by decide), liftSeeds9[8]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds0[10]'(by decide), liftSeeds10[0]'(by decide)]
theorem checked1277 : row1277.checked bank1277 = true := by decide +kernel

def row1278 : ShortRow := ⟨35569353295, [3], true, [7906679620136, 7906710340105, 7906710340618, 7906711077400, 7908254082184, 8053311832836], [], [(8, 0), (12, 0), (72, 1), (76, 2), (264, 3), (328, 1)]⟩
def bank1278 : Array TriangleSevenLiftSeed := #[liftSeeds1[7]'(by decide), liftSeeds6[0]'(by decide), liftSeeds23[9]'(by decide), liftSeeds9[18]'(by decide)]
theorem checked1278 : row1278.checked bank1278 = true := by decide +kernel

def row1279 : ShortRow := ⟨35569353367, [0], true, [4994226144001, 7906710340105, 7906720908336, 7908356687040, 7906846737504, 7908325229728], [519, 594], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 4), (21, 5), (33, 6), (35, 6), (37, 6), (65, 7), (67, 7), (69, 7), (81, 7), (85, 7), (129, 8), (131, 9), (133, 10), (145, 11), (147, 11), (149, 11)]⟩
def bank1279 : Array TriangleSevenLiftSeed := #[liftSeeds0[12]'(by decide), liftSeeds1[2]'(by decide), liftSeeds1[5]'(by decide), liftSeeds2[19]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds0[3]'(by decide), liftSeeds7[3]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked1279 : row1279.checked bank1279 = true := by decide +kernel

def row1280 : ShortRow := ⟨35569353487, [3], true, [7339850892040, 7906679620136, 7906710340105, 7906710340618, 7906711077400, 7908254082184], [], [(8, 0), (12, 0), (72, 1), (76, 2)]⟩
def bank1280 : Array TriangleSevenLiftSeed := #[liftSeeds1[7]'(by decide), liftSeeds6[0]'(by decide), liftSeeds23[9]'(by decide)]
theorem checked1280 : row1280.checked bank1280 = true := by decide +kernel

def row1281 : ShortRow := ⟨35569353495, [0, 3, 5, 6, 8], false, [4994226144001, 7906679620648, 7908356687040, 7906710340618, 7906720908336, 8053311833348, 7906711077912, 7906846737504, 7908325229728, 7906710340105, 7924462814592, 7339850892552, 7908254082184], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (19, 4), (21, 5), (33, 6), (34, 7), (35, 6), (36, 8), (37, 6), (38, 7), (65, 9), (66, 10), (67, 9), (68, 11), (69, 9), (70, 11), (72, 12), (76, 11), (80, 13), (81, 9), (82, 14), (83, 9), (84, 11), (85, 9), (86, 11), (129, 15), (131, 16), (133, 17), (145, 18), (147, 18), (149, 18), (258, 19), (272, 20), (274, 20), (288, 21), (290, 7), (320, 22), (322, 19), (336, 20), (338, 20)]⟩
def bank1281 : Array TriangleSevenLiftSeed := #[liftSeeds1[2]'(by decide), liftSeeds1[5]'(by decide), liftSeeds1[18]'(by decide), liftSeeds2[19]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds0[3]'(by decide), liftSeeds23[5]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[4]'(by decide), liftSeeds6[16]'(by decide), liftSeeds7[3]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide), liftSeeds9[8]'(by decide), liftSeeds32[30]'(by decide), liftSeeds0[10]'(by decide), liftSeeds9[26]'(by decide)]
theorem checked1281 : row1281.checked bank1281 = true := by decide +kernel

def row1282 : ShortRow := ⟨35569353623, [5], true, [7906679620648, 7906720908336, 7906846737504, 7908325229728, 4994226144001, 8053311833348], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (288, 4), (290, 2)]⟩
def bank1282 : Array TriangleSevenLiftSeed := #[liftSeeds20[1]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked1282 : row1282.checked bank1282 = true := by decide +kernel

def row1283 : ShortRow := ⟨35569355287, [8], true, [4994226144001, 7924462814592, 8053311833348, 7906679620648, 7906710340618, 7906720908336, 7906711077912, 7906846737504, 7906842559560], [], [(256, 0), (258, 1), (264, 2), (272, 3), (274, 3), (288, 4), (290, 5), (320, 6), (322, 1), (336, 3), (338, 3)]⟩
def bank1283 : Array TriangleSevenLiftSeed := #[liftSeeds8[29]'(by decide), liftSeeds9[6]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide), liftSeeds9[28]'(by decide)]
theorem checked1283 : row1283.checked bank1283 = true := by decide +kernel

def row1284 : ShortRow := ⟨35569355543, [5], true, [7906679620648, 7906720908336, 7906846737504, 7908325229728, 4994226144001, 8053311833348], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (288, 4), (290, 2)]⟩
def bank1284 : Array TriangleSevenLiftSeed := #[liftSeeds20[2]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked1284 : row1284.checked bank1284 = true := by decide +kernel

def row1285 : ShortRow := ⟨35569361431, [3], true, [7906679620648, 7906710340105, 7906710340618, 7906711077912, 7908256048264, 8053311833348], [], [(8, 0), (12, 1), (72, 2), (76, 3), (264, 4), (328, 4)]⟩
def bank1285 : Array TriangleSevenLiftSeed := #[liftSeeds17[0]'(by decide), liftSeeds1[18]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked1285 : row1285.checked bank1285 = true := by decide +kernel

def row1286 : ShortRow := ⟨35569386007, [3], true, [7906679620648, 7906710340105, 7906710340618, 7906711077912, 7908254081672, 8053311833348], [], [(8, 0), (12, 1), (72, 2), (76, 3), (264, 4), (328, 4)]⟩
def bank1286 : Array TriangleSevenLiftSeed := #[liftSeeds17[1]'(by decide), liftSeeds1[18]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked1286 : row1286.checked bank1286 = true := by decide +kernel

def row1287 : ShortRow := ⟨35569386135, [3], true, [7906679620648, 7906710340105, 7906710340618, 7906711077912, 7908254081672, 8053311833348], [], [(8, 0), (12, 1), (72, 2), (76, 3), (264, 4), (328, 4)]⟩
def bank1287 : Array TriangleSevenLiftSeed := #[liftSeeds17[1]'(by decide), liftSeeds1[18]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked1287 : row1287.checked bank1287 = true := by decide +kernel

def row1288 : ShortRow := ⟨35569386263, [3], true, [7339850892552, 7906679620648, 7906710340105, 7906710340618, 7906711077912, 7908254081672], [], [(8, 0), (12, 1), (72, 2), (76, 3)]⟩
def bank1288 : Array TriangleSevenLiftSeed := #[liftSeeds17[1]'(by decide), liftSeeds1[18]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide)]
theorem checked1288 : row1288.checked bank1288 = true := by decide +kernel

def row1289 : ShortRow := ⟨35569418775, [0], true, [4994226144001, 7906710340105, 7906720908336, 7908356687040, 7906846737504, 7908325229728], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 4), (21, 5), (33, 6), (35, 6), (37, 6), (65, 7), (67, 7), (69, 7), (81, 7), (83, 7), (85, 7), (129, 8), (131, 9), (133, 10), (145, 11), (147, 11), (149, 11)]⟩
def bank1289 : Array TriangleSevenLiftSeed := #[liftSeeds0[13]'(by decide), liftSeeds1[2]'(by decide), liftSeeds1[5]'(by decide), liftSeeds2[17]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds0[3]'(by decide), liftSeeds7[1]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked1289 : row1289.checked bank1289 = true := by decide +kernel

def row1290 : ShortRow := ⟨35569418783, [0], true, [4994226144001, 7906710340105, 7906720907824, 7908356686528, 7906846736992, 7908325229216], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 4), (21, 5), (33, 6), (35, 6), (37, 6), (65, 7), (67, 7), (69, 7), (81, 7), (83, 7), (85, 7), (129, 8), (131, 9), (133, 10), (145, 11), (147, 11), (149, 11)]⟩
def bank1290 : Array TriangleSevenLiftSeed := #[liftSeeds0[13]'(by decide), liftSeeds1[2]'(by decide), liftSeeds1[5]'(by decide), liftSeeds2[17]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds0[3]'(by decide), liftSeeds7[1]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked1290 : row1290.checked bank1290 = true := by decide +kernel

def row1291 : ShortRow := ⟨35569418807, [0], true, [4994226144001, 7906710340105, 7906720908336, 7908356687040, 7906846737504, 7908325229728], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 4), (21, 5), (33, 6), (35, 6), (37, 6), (65, 7), (67, 7), (69, 7), (81, 7), (83, 7), (85, 7), (129, 8), (131, 9), (133, 10), (145, 11), (147, 11), (149, 11)]⟩
def bank1291 : Array TriangleSevenLiftSeed := #[liftSeeds0[13]'(by decide), liftSeeds1[2]'(by decide), liftSeeds1[5]'(by decide), liftSeeds2[17]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds0[3]'(by decide), liftSeeds7[1]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked1291 : row1291.checked bank1291 = true := by decide +kernel

def row1292 : ShortRow := ⟨35569418903, [0], true, [4994226144001, 7906710340105, 7906720908336, 7908356687040, 7906846737504, 7908325229728], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 4), (21, 5), (33, 6), (35, 6), (37, 6), (65, 7), (67, 7), (69, 7), (81, 7), (83, 7), (85, 7), (129, 8), (131, 9), (133, 10), (145, 11), (147, 11), (149, 11)]⟩
def bank1292 : Array TriangleSevenLiftSeed := #[liftSeeds0[13]'(by decide), liftSeeds1[2]'(by decide), liftSeeds1[5]'(by decide), liftSeeds2[17]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds0[3]'(by decide), liftSeeds7[1]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked1292 : row1292.checked bank1292 = true := by decide +kernel

def row1293 : ShortRow := ⟨35569419031, [0], true, [4994226144001, 7906710340105, 7906720908336, 7908356687040, 7906846737504, 7908325229728], [519, 596], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 4), (21, 5), (33, 6), (35, 6), (37, 6), (65, 7), (67, 7), (69, 7), (81, 7), (83, 7), (129, 8), (131, 9), (133, 10), (145, 11), (147, 11), (149, 11)]⟩
def bank1293 : Array TriangleSevenLiftSeed := #[liftSeeds0[13]'(by decide), liftSeeds1[2]'(by decide), liftSeeds1[5]'(by decide), liftSeeds2[17]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds0[3]'(by decide), liftSeeds7[1]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked1293 : row1293.checked bank1293 = true := by decide +kernel

def row1294 : ShortRow := ⟨35569484303, [3], true, [7906679620136, 7906710340105, 7906710340618, 7906711077400, 7908254082184, 8053311832836], [], [(8, 0), (12, 0), (72, 1), (76, 2), (264, 3), (328, 1)]⟩
def bank1294 : Array TriangleSevenLiftSeed := #[liftSeeds1[7]'(by decide), liftSeeds6[0]'(by decide), liftSeeds23[9]'(by decide), liftSeeds9[18]'(by decide)]
theorem checked1294 : row1294.checked bank1294 = true := by decide +kernel

def row1295 : ShortRow := ⟨35569484311, [3], true, [7906679620648, 7906710340105, 7906710340618, 7906711077912, 7908254082184, 8053311833348], [], [(8, 0), (12, 1), (72, 2), (76, 3), (264, 4), (328, 4)]⟩
def bank1295 : Array TriangleSevenLiftSeed := #[liftSeeds17[2]'(by decide), liftSeeds1[18]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked1295 : row1295.checked bank1295 = true := by decide +kernel

def row1296 : ShortRow := ⟨35569484367, [3], true, [7906679620136, 7906710340105, 7906710340618, 7906711077400, 7908254082184, 8053311832836], [], [(8, 0), (12, 0), (72, 1), (76, 2), (264, 0), (328, 1)]⟩
def bank1296 : Array TriangleSevenLiftSeed := #[liftSeeds1[7]'(by decide), liftSeeds6[0]'(by decide), liftSeeds23[9]'(by decide)]
theorem checked1296 : row1296.checked bank1296 = true := by decide +kernel

def row1297 : ShortRow := ⟨35569484439, [3], true, [7906679620648, 7906710340105, 7906710340618, 7906711077912, 7908254082184, 8053311833348], [], [(8, 0), (12, 1), (72, 2), (76, 3), (264, 4), (328, 4)]⟩
def bank1297 : Array TriangleSevenLiftSeed := #[liftSeeds17[2]'(by decide), liftSeeds1[18]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked1297 : row1297.checked bank1297 = true := by decide +kernel

def row1298 : ShortRow := ⟨35569484559, [3], true, [7339850892040, 7906679620136, 7906710340105, 7906710340618, 7906711077400, 7908254082184], [], [(8, 0), (12, 0), (72, 1), (76, 2)]⟩
def bank1298 : Array TriangleSevenLiftSeed := #[liftSeeds1[7]'(by decide), liftSeeds6[0]'(by decide), liftSeeds23[9]'(by decide)]
theorem checked1298 : row1298.checked bank1298 = true := by decide +kernel

def row1299 : ShortRow := ⟨35569484567, [3], true, [7339850892552, 7906679620648, 7906710340105, 7906710340618, 7906711077912, 7908254082184], [], [(8, 0), (12, 1), (72, 2), (76, 3)]⟩
def bank1299 : Array TriangleSevenLiftSeed := #[liftSeeds17[2]'(by decide), liftSeeds1[18]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide)]
theorem checked1299 : row1299.checked bank1299 = true := by decide +kernel

def row1300 : ShortRow := ⟨35569549847, [0], true, [4994226144001, 7906643493409, 7906710340105, 7908289840272, 7908356687040], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 4), (21, 5), (65, 6), (67, 6), (69, 6), (81, 6), (83, 6), (85, 6), (129, 7), (131, 8), (133, 9)]⟩
def bank1300 : Array TriangleSevenLiftSeed := #[liftSeeds0[14]'(by decide), liftSeeds1[2]'(by decide), liftSeeds1[5]'(by decide), liftSeeds2[19]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[3]'(by decide), liftSeeds7[3]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide)]
theorem checked1300 : row1300.checked bank1300 = true := by decide +kernel

def row1301 : ShortRow := ⟨35569549855, [0], true, [4994226144001, 7906643493409, 7906710340105, 7908289839760, 7908356686528], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 4), (21, 5), (65, 6), (67, 6), (69, 6), (81, 6), (83, 6), (85, 6), (129, 7), (131, 8), (133, 9)]⟩
def bank1301 : Array TriangleSevenLiftSeed := #[liftSeeds0[14]'(by decide), liftSeeds1[2]'(by decide), liftSeeds1[5]'(by decide), liftSeeds2[19]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[3]'(by decide), liftSeeds7[3]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide)]
theorem checked1301 : row1301.checked bank1301 = true := by decide +kernel

def row1302 : ShortRow := ⟨35569549879, [0], true, [4994226144001, 7906643493409, 7906710340105, 7908289840272, 7908356687040], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 4), (21, 5), (65, 6), (67, 6), (69, 6), (81, 6), (83, 6), (85, 6), (129, 7), (131, 8), (133, 9)]⟩
def bank1302 : Array TriangleSevenLiftSeed := #[liftSeeds0[14]'(by decide), liftSeeds1[2]'(by decide), liftSeeds1[5]'(by decide), liftSeeds2[19]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[3]'(by decide), liftSeeds7[3]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide)]
theorem checked1302 : row1302.checked bank1302 = true := by decide +kernel

def row1303 : ShortRow := ⟨35569615383, [3], true, [7906679620648, 7906710340105, 7906710340618, 7906711077912, 7908254082184, 8053311833348], [], [(8, 0), (12, 1), (72, 2), (76, 3), (264, 4), (328, 4)]⟩
def bank1303 : Array TriangleSevenLiftSeed := #[liftSeeds17[3]'(by decide), liftSeeds1[18]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked1303 : row1303.checked bank1303 = true := by decide +kernel

def row1304 : ShortRow := ⟨35569680919, [0], true, [4994226144001, 7906643493409, 7906710340105, 7908289840272, 7908356687040], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 4), (21, 5), (65, 6), (67, 6), (69, 6), (81, 6), (83, 6), (85, 6), (129, 7), (131, 8), (133, 9)]⟩
def bank1304 : Array TriangleSevenLiftSeed := #[liftSeeds0[13]'(by decide), liftSeeds1[2]'(by decide), liftSeeds1[5]'(by decide), liftSeeds2[17]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[3]'(by decide), liftSeeds7[1]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide)]
theorem checked1304 : row1304.checked bank1304 = true := by decide +kernel

def row1305 : ShortRow := ⟨35569746455, [3], true, [7906679620648, 7906710340105, 7906710340618, 7906711077912, 7908254082184, 8053311833348], [], [(8, 0), (12, 1), (72, 2), (76, 3), (264, 4), (328, 4)]⟩
def bank1305 : Array TriangleSevenLiftSeed := #[liftSeeds17[2]'(by decide), liftSeeds1[18]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked1305 : row1305.checked bank1305 = true := by decide +kernel

def row1306 : ShortRow := ⟨35569746711, [3], true, [7339850892552, 7906679620648, 7906710340105, 7906710340618, 7906711077912, 7908254082184], [], [(8, 0), (12, 1), (72, 2), (76, 3)]⟩
def bank1306 : Array TriangleSevenLiftSeed := #[liftSeeds17[2]'(by decide), liftSeeds1[18]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide)]
theorem checked1306 : row1306.checked bank1306 = true := by decide +kernel

def row1307 : ShortRow := ⟨35572957711, [5], true, [7906720907824, 7906846736992, 5854288577282, 7906710340105, 7924462814080, 7906710340618, 8053311832836, 7922248516872], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 0), (44, 0), (160, 0), (161, 1), (162, 2), (163, 1), (164, 0), (165, 1), (166, 2), (168, 0), (172, 0), (288, 3), (289, 1)]⟩
def bank1307 : Array TriangleSevenLiftSeed := #[liftSeeds0[0]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked1307 : row1307.checked bank1307 = true := by decide +kernel

def row1308 : ShortRow := ⟨35572957727, [5], true, [7906720907824, 7906846736992, 4994226144001, 7906710340618, 7924462814080, 7906710340105, 8053311832836, 5854288577282, 7922248516872], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 0), (44, 0), (160, 0), (161, 1), (162, 2), (163, 1), (164, 0), (165, 1), (166, 2), (168, 3), (172, 3), (288, 4)]⟩
def bank1308 : Array TriangleSevenLiftSeed := #[liftSeeds0[0]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds32[13]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked1308 : row1308.checked bank1308 = true := by decide +kernel

def row1309 : ShortRow := ⟨35572957743, [5], true, [7906720907824, 7906846736992, 5854288577282, 7906710340105, 7924462814080, 7906710340618, 8053311832836, 7193249399553, 7922248516872], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 0), (44, 0), (160, 0), (161, 1), (162, 2), (163, 1), (164, 0), (165, 1), (166, 2), (168, 0), (172, 3), (288, 4)]⟩
def bank1309 : Array TriangleSevenLiftSeed := #[liftSeeds0[0]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds32[17]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked1309 : row1309.checked bank1309 = true := by decide +kernel

def row1310 : ShortRow := ⟨35572957751, [4], true, [7906711077912, 7906720908336, 4994226144001, 7908356687040, 7193249400066, 8053311833348, 7193253578048, 7924462814592], [519], [(16, 0), (17, 1), (18, 2), (19, 3), (20, 4), (21, 5), (22, 6), (80, 7), (81, 8), (82, 9), (83, 8), (84, 10), (85, 8), (86, 10), (144, 11), (145, 11), (146, 11), (147, 11), (148, 11), (149, 11), (150, 11), (272, 12)]⟩
def bank1310 : Array TriangleSevenLiftSeed := #[liftSeeds1[31]'(by decide), liftSeeds2[11]'(by decide), liftSeeds2[30]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[22]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[2]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[16]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[7]'(by decide), liftSeeds32[30]'(by decide)]
theorem checked1310 : row1310.checked bank1310 = true := by decide +kernel

def row1311 : ShortRow := ⟨35572958007, [5], true, [7906720908336, 7906846737504, 4994226144001, 7906710340618, 7924462814592, 7906710340105, 8053311833348, 7193249400066, 7339850892552], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 3), (44, 4), (160, 5), (161, 1), (162, 2), (163, 1), (164, 5), (165, 1), (166, 2), (168, 6), (172, 6), (288, 7)]⟩
def bank1311 : Array TriangleSevenLiftSeed := #[liftSeeds20[9]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds5[3]'(by decide), liftSeeds31[29]'(by decide), liftSeeds8[15]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked1311 : row1311.checked bank1311 = true := by decide +kernel

def row1312 : ShortRow := ⟨35572958743, [0, 3, 4, 6, 8], false, [4994226144001, 7906710340618, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906846737504, 4996440441616, 7906711077912, 7924462814592, 7906842559048, 7922248516872], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (18, 4), (19, 5), (20, 6), (21, 7), (22, 8), (33, 9), (35, 9), (37, 9), (40, 10), (44, 11), (65, 12), (66, 13), (67, 12), (68, 14), (69, 12), (70, 14), (80, 15), (81, 12), (82, 16), (83, 12), (84, 14), (85, 12), (86, 14), (129, 17), (131, 18), (133, 19), (136, 20), (140, 20), (144, 21), (145, 21), (146, 21), (147, 21), (148, 21), (149, 21), (150, 21), (161, 9), (163, 9), (165, 9), (168, 20), (172, 20), (258, 22), (288, 23), (290, 24), (320, 25), (322, 25)]⟩
def bank1312 : Array TriangleSevenLiftSeed := #[liftSeeds28[30]'(by decide), liftSeeds14[17]'(by decide), liftSeeds1[22]'(by decide), liftSeeds2[20]'(by decide), liftSeeds19[14]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[22]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds5[3]'(by decide), liftSeeds31[29]'(by decide), liftSeeds0[3]'(by decide), liftSeeds23[6]'(by decide), liftSeeds23[8]'(by decide), liftSeeds6[10]'(by decide), liftSeeds6[16]'(by decide), liftSeeds24[17]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds27[0]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide), liftSeeds33[3]'(by decide)]
theorem checked1312 : row1312.checked bank1312 = true := by decide +kernel

def row1313 : ShortRow := ⟨35572959895, [0, 3, 5, 6, 8], false, [4994226144001, 7906710340618, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906846737504, 7906711077912, 7924462814592, 7906720785448, 7906842559560, 7922248516872], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (19, 4), (21, 5), (33, 6), (34, 7), (35, 6), (36, 8), (37, 6), (38, 7), (65, 9), (66, 10), (67, 9), (68, 11), (69, 9), (70, 11), (80, 12), (81, 9), (82, 13), (83, 9), (84, 11), (85, 9), (86, 11), (129, 14), (131, 15), (133, 16), (136, 17), (140, 17), (145, 18), (147, 18), (149, 18), (160, 19), (161, 6), (162, 7), (163, 6), (164, 19), (165, 6), (166, 7), (258, 20), (272, 21), (274, 21), (288, 22), (290, 7), (320, 23), (322, 20), (336, 21), (338, 21)]⟩
def bank1313 : Array TriangleSevenLiftSeed := #[liftSeeds11[27]'(by decide), liftSeeds13[30]'(by decide), liftSeeds31[4]'(by decide), liftSeeds2[13]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[15]'(by decide), liftSeeds0[3]'(by decide), liftSeeds32[1]'(by decide), liftSeeds23[8]'(by decide), liftSeeds6[6]'(by decide), liftSeeds6[16]'(by decide), liftSeeds6[29]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds25[10]'(by decide), liftSeeds9[6]'(by decide), liftSeeds32[30]'(by decide), liftSeeds0[10]'(by decide), liftSeeds9[25]'(by decide)]
theorem checked1313 : row1313.checked bank1313 = true := by decide +kernel

def row1314 : ShortRow := ⟨35572960023, [7], true, [7908356687040, 7924462814592, 7906710340105, 7906720908336, 7906710340618, 7906711077912], [519], [(128, 0), (129, 1), (130, 2), (131, 3), (132, 4), (133, 5), (134, 6), (136, 7), (140, 7), (144, 8), (145, 8), (146, 8), (147, 8), (148, 8), (149, 8), (150, 8), (160, 9), (161, 10), (162, 11), (163, 10), (164, 9), (165, 10), (166, 11), (168, 7), (172, 7)]⟩
def bank1314 : Array TriangleSevenLiftSeed := #[liftSeeds6[19]'(by decide), liftSeeds6[29]'(by decide), liftSeeds7[13]'(by decide), liftSeeds7[25]'(by decide), liftSeeds7[27]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds25[10]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked1314 : row1314.checked bank1314 = true := by decide +kernel

def row1315 : ShortRow := ⟨35572960791, [0, 3, 4, 6, 8], false, [4994226144001, 7906710340618, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906846737504, 4996440441616, 7906711077912, 7924462814592, 7906842559048, 7922248516872], [519, 547], [(3, 0), (5, 1), (12, 2), (17, 3), (18, 4), (19, 5), (20, 6), (21, 7), (22, 8), (33, 9), (37, 9), (40, 10), (44, 11), (65, 12), (66, 13), (67, 12), (68, 14), (69, 12), (70, 14), (80, 15), (81, 12), (82, 16), (83, 12), (84, 14), (85, 12), (86, 14), (129, 17), (131, 18), (133, 19), (136, 20), (140, 20), (144, 21), (145, 21), (146, 21), (147, 21), (148, 21), (149, 21), (150, 21), (161, 9), (165, 9), (168, 20), (172, 20), (258, 22), (288, 23), (290, 24), (320, 25), (322, 22)]⟩
def bank1315 : Array TriangleSevenLiftSeed := #[liftSeeds28[30]'(by decide), liftSeeds13[31]'(by decide), liftSeeds31[4]'(by decide), liftSeeds2[13]'(by decide), liftSeeds19[14]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[16]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds5[3]'(by decide), liftSeeds31[29]'(by decide), liftSeeds0[3]'(by decide), liftSeeds23[6]'(by decide), liftSeeds23[8]'(by decide), liftSeeds6[6]'(by decide), liftSeeds6[16]'(by decide), liftSeeds6[29]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds9[6]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide), liftSeeds9[28]'(by decide)]
theorem checked1315 : row1315.checked bank1315 = true := by decide +kernel

def row1316 : ShortRow := ⟨35572961815, [3, 4, 6, 7, 8], false, [4994226144001, 7906710340618, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906846737504, 7486451647760, 7906711077912, 7924462814592, 7922248516872], [519], [(12, 0), (17, 1), (18, 2), (19, 3), (20, 4), (21, 5), (22, 6), (40, 7), (44, 8), (65, 9), (66, 10), (67, 9), (68, 11), (69, 9), (70, 11), (72, 12), (76, 11), (80, 13), (81, 9), (82, 14), (83, 9), (84, 11), (85, 9), (86, 11), (129, 15), (130, 16), (131, 17), (132, 18), (133, 19), (134, 20), (136, 21), (140, 21), (144, 22), (145, 22), (146, 22), (147, 22), (148, 22), (149, 22), (150, 22), (160, 23), (161, 24), (162, 25), (163, 24), (164, 23), (165, 24), (166, 25), (168, 21), (172, 21), (258, 26), (288, 27), (290, 25), (320, 28), (322, 26)]⟩
def bank1316 : Array TriangleSevenLiftSeed := #[liftSeeds1[16]'(by decide), liftSeeds2[14]'(by decide), liftSeeds19[15]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[22]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds5[3]'(by decide), liftSeeds31[29]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[20]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[7]'(by decide), liftSeeds6[16]'(by decide), liftSeeds6[30]'(by decide), liftSeeds7[14]'(by decide), liftSeeds7[25]'(by decide), liftSeeds25[0]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds8[23]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds9[7]'(by decide), liftSeeds0[10]'(by decide), liftSeeds33[3]'(by decide)]
theorem checked1316 : row1316.checked bank1316 = true := by decide +kernel

def row1317 : ShortRow := ⟨35572962839, [0, 3, 4, 6, 8], false, [4994226144001, 7906710340618, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906846737504, 4996440441616, 7906711077912, 7924462814592, 7906842559048, 7922248516872], [519, 549], [(3, 0), (5, 1), (12, 2), (17, 3), (18, 4), (19, 5), (20, 6), (21, 7), (22, 8), (33, 9), (35, 9), (40, 10), (44, 11), (65, 12), (66, 13), (67, 12), (68, 14), (69, 12), (70, 14), (80, 15), (81, 12), (82, 16), (83, 12), (84, 14), (85, 12), (86, 14), (129, 17), (131, 18), (133, 19), (136, 20), (140, 20), (144, 21), (145, 21), (146, 21), (147, 21), (148, 21), (149, 21), (150, 21), (161, 9), (163, 9), (168, 20), (172, 20), (258, 22), (288, 23), (290, 24), (320, 25), (322, 22)]⟩
def bank1317 : Array TriangleSevenLiftSeed := #[liftSeeds28[30]'(by decide), liftSeeds14[17]'(by decide), liftSeeds1[16]'(by decide), liftSeeds2[14]'(by decide), liftSeeds19[15]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[22]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds5[3]'(by decide), liftSeeds31[29]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[20]'(by decide), liftSeeds23[8]'(by decide), liftSeeds6[7]'(by decide), liftSeeds6[16]'(by decide), liftSeeds6[30]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds9[7]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide), liftSeeds33[3]'(by decide)]
theorem checked1317 : row1317.checked bank1317 = true := by decide +kernel

def row1318 : ShortRow := ⟨35572963863, [0, 3, 4, 6, 8], false, [4994226144001, 7906710340618, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906846737504, 7486451647760, 7906711077912, 7924462814592, 7906842559560, 7922248516872], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (18, 4), (19, 5), (20, 6), (21, 7), (22, 8), (33, 9), (35, 9), (37, 9), (40, 10), (44, 11), (65, 12), (66, 13), (67, 12), (68, 14), (69, 12), (70, 14), (80, 15), (81, 12), (82, 16), (83, 12), (84, 14), (85, 12), (86, 14), (129, 17), (131, 18), (133, 19), (136, 20), (140, 20), (144, 21), (145, 21), (146, 21), (147, 21), (148, 21), (149, 21), (150, 21), (161, 9), (163, 9), (165, 9), (168, 20), (172, 20), (258, 22), (288, 23), (290, 24), (320, 25), (322, 22)]⟩
def bank1318 : Array TriangleSevenLiftSeed := #[liftSeeds28[31]'(by decide), liftSeeds29[13]'(by decide), liftSeeds1[16]'(by decide), liftSeeds2[14]'(by decide), liftSeeds19[15]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[16]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds5[3]'(by decide), liftSeeds31[29]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[20]'(by decide), liftSeeds23[8]'(by decide), liftSeeds6[7]'(by decide), liftSeeds6[16]'(by decide), liftSeeds6[30]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds9[6]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide), liftSeeds9[28]'(by decide)]
theorem checked1318 : row1318.checked bank1318 = true := by decide +kernel

def row1319 : ShortRow := ⟨35572963991, [4], true, [7486451647760, 7906711077912, 7906720908336, 7908356687040], [519], [(16, 0), (17, 1), (18, 2), (19, 3), (20, 4), (21, 5), (22, 6), (80, 7), (81, 8), (82, 9), (83, 8), (84, 10), (85, 8), (86, 10), (144, 11), (145, 11), (146, 11), (147, 11), (148, 11), (149, 11), (150, 11)]⟩
def bank1319 : Array TriangleSevenLiftSeed := #[liftSeeds31[5]'(by decide), liftSeeds2[14]'(by decide), liftSeeds19[15]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[16]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[7]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[16]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked1319 : row1319.checked bank1319 = true := by decide +kernel

def row1320 : ShortRow := ⟨35572990479, [5], true, [7906720907824, 7906846736992, 5580381807368, 5854288577282, 7906710340105, 7906710340618, 7924462814080, 7908254081672, 8053311832836], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 0), (44, 0), (160, 0), (161, 1), (162, 2), (163, 1), (164, 0), (165, 1), (166, 2), (288, 3), (289, 1)]⟩
def bank1320 : Array TriangleSevenLiftSeed := #[liftSeeds0[0]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked1320 : row1320.checked bank1320 = true := by decide +kernel

def row1321 : ShortRow := ⟨35572990487, [5], true, [4994328748832, 7906720908336, 7906846737504, 7906710340105, 7906710340618, 7908254081672], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 0), (44, 0), (160, 0), (161, 1), (162, 2), (163, 1), (164, 0), (165, 1), (166, 2)]⟩
def bank1321 : Array TriangleSevenLiftSeed := #[liftSeeds3[31]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked1321 : row1321.checked bank1321 = true := by decide +kernel

def row1322 : ShortRow := ⟨35572990495, [5], true, [4994328748832, 7906720907824, 7906846736992, 7906710340105, 7906710340618, 7908254081672], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 0), (44, 3), (160, 0), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank1322 : Array TriangleSevenLiftSeed := #[liftSeeds0[0]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds3[31]'(by decide)]
theorem checked1322 : row1322.checked bank1322 = true := by decide +kernel

def row1323 : ShortRow := ⟨35572990511, [5], true, [7193352004384, 7906720907824, 7906846736992, 7906710340105, 7906710340618, 7908254081672], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 0), (44, 3), (160, 0), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank1323 : Array TriangleSevenLiftSeed := #[liftSeeds0[0]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds33[15]'(by decide)]
theorem checked1323 : row1323.checked bank1323 = true := by decide +kernel

def row1324 : ShortRow := ⟨35572990519, [5], true, [4994328748832, 7906720908336, 7906846737504, 7906710340105, 7906710340618, 7908254081672], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 0), (44, 0), (160, 0), (161, 1), (162, 2), (163, 1), (164, 0), (165, 1), (166, 2)]⟩
def bank1324 : Array TriangleSevenLiftSeed := #[liftSeeds3[31]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked1324 : row1324.checked bank1324 = true := by decide +kernel

def row1325 : ShortRow := ⟨35572990743, [5], true, [4994328748832, 7906720908336, 7906846737504, 7906710340105, 7906710340618, 7908254081672], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 0), (44, 0), (160, 0), (161, 1), (162, 2), (163, 1), (164, 0), (165, 1), (166, 2)]⟩
def bank1325 : Array TriangleSevenLiftSeed := #[liftSeeds3[31]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked1325 : row1325.checked bank1325 = true := by decide +kernel

def row1326 : ShortRow := ⟨35572990775, [5], true, [4994328748832, 7906720908336, 7906846737504, 7906710340105, 7906710340618, 7908254081672], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 0), (44, 0), (160, 0), (161, 1), (162, 2), (163, 1), (164, 0), (165, 1), (166, 2)]⟩
def bank1326 : Array TriangleSevenLiftSeed := #[liftSeeds3[31]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked1326 : row1326.checked bank1326 = true := by decide +kernel

def row1327 : ShortRow := ⟨35573023247, [5], true, [5434019316512, 7906720907824, 7906846736992, 7906710340105, 7906710340618, 7908254082184], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 0), (44, 0), (160, 0), (161, 1), (162, 2), (163, 1), (164, 0), (165, 1), (166, 2)]⟩
def bank1327 : Array TriangleSevenLiftSeed := #[liftSeeds0[0]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide)]
theorem checked1327 : row1327.checked bank1327 = true := by decide +kernel

def row1328 : ShortRow := ⟨35573023263, [5], true, [5434019316512, 7906720907824, 7906846736992, 7906710340105, 7906710340618, 7908254082184], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 0), (44, 3), (160, 0), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank1328 : Array TriangleSevenLiftSeed := #[liftSeeds0[0]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide)]
theorem checked1328 : row1328.checked bank1328 = true := by decide +kernel

def row1329 : ShortRow := ⟨35573023279, [5], true, [5434019316512, 7906720907824, 7906846736992, 7906710340105, 7906710340618, 7908254082184], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 0), (44, 3), (160, 0), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank1329 : Array TriangleSevenLiftSeed := #[liftSeeds0[0]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds33[15]'(by decide)]
theorem checked1329 : row1329.checked bank1329 = true := by decide +kernel

def row1330 : ShortRow := ⟨35573023287, [5], true, [7193352004896, 7906720908336, 7906846737504, 7906710340105, 7906710340618, 7908254082184], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank1330 : Array TriangleSevenLiftSeed := #[liftSeeds20[10]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[3]'(by decide), liftSeeds8[13]'(by decide)]
theorem checked1330 : row1330.checked bank1330 = true := by decide +kernel

def row1331 : ShortRow := ⟨35573023383, [0], true, [4994226144001, 7906710340105, 7906720908336, 7908356687040, 7906846737504], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 4), (21, 5), (33, 6), (35, 6), (37, 6), (65, 7), (67, 7), (69, 7), (81, 7), (83, 7), (85, 7), (129, 8), (131, 9), (133, 10), (145, 11), (147, 11), (149, 11), (161, 6), (163, 6), (165, 6)]⟩
def bank1331 : Array TriangleSevenLiftSeed := #[liftSeeds10[9]'(by decide), liftSeeds12[3]'(by decide), liftSeeds14[8]'(by decide), liftSeeds2[16]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[27]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked1331 : row1331.checked bank1331 = true := by decide +kernel

def row1332 : ShortRow := ⟨35573023511, [5], true, [7906720908336, 7906846737504, 4994226144001, 7906710340618, 7908254082184, 8053311833348, 7906710340105, 7924462814592, 7339850892552], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2), (288, 6), (290, 2)]⟩
def bank1332 : Array TriangleSevenLiftSeed := #[liftSeeds20[11]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[3]'(by decide), liftSeeds8[15]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked1332 : row1332.checked bank1332 = true := by decide +kernel

def row1333 : ShortRow := ⟨35573023543, [5], true, [7193352004896, 7906720908336, 7906846737504, 7906710340105, 7906710340618, 7908254082184], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank1333 : Array TriangleSevenLiftSeed := #[liftSeeds20[9]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[3]'(by decide), liftSeeds8[15]'(by decide)]
theorem checked1333 : row1333.checked bank1333 = true := by decide +kernel

def row1334 : ShortRow := ⟨35573025303, [5], true, [7906720908336, 7906846737504, 4994226144001, 7906710340618, 7908254082184, 8053311833348, 7906710340105, 7924462814592, 7922248516872], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2), (288, 6), (290, 2)]⟩
def bank1334 : Array TriangleSevenLiftSeed := #[liftSeeds20[12]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[3]'(by decide), liftSeeds25[10]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked1334 : row1334.checked bank1334 = true := by decide +kernel

def row1335 : ShortRow := ⟨35573025431, [5], true, [7906720785448, 7906720908336, 7906846737504, 4994226144001, 7924462814592, 8053311833348], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (160, 4), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2), (288, 5), (290, 2)]⟩
def bank1335 : Array TriangleSevenLiftSeed := #[liftSeeds31[15]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds25[10]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked1335 : row1335.checked bank1335 = true := by decide +kernel

def row1336 : ShortRow := ⟨35573027479, [4], true, [7486451647760, 7906711077912, 7906720908336, 7908356687040], [519], [(16, 0), (17, 1), (18, 2), (19, 3), (20, 4), (21, 5), (22, 6), (80, 7), (81, 8), (82, 9), (83, 8), (84, 10), (85, 8), (86, 10), (144, 11), (145, 11), (146, 11), (147, 11), (148, 11), (149, 11), (150, 11)]⟩
def bank1336 : Array TriangleSevenLiftSeed := #[liftSeeds31[5]'(by decide), liftSeeds2[14]'(by decide), liftSeeds19[15]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[19]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[7]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[16]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked1336 : row1336.checked bank1336 = true := by decide +kernel

def row1337 : ShortRow := ⟨35573029399, [4], true, [7486451647760, 7906711077912, 7906720908336, 7908356687040], [519], [(16, 0), (17, 1), (18, 2), (19, 3), (20, 4), (21, 5), (22, 6), (80, 7), (81, 8), (82, 9), (83, 8), (84, 10), (85, 8), (86, 10), (144, 11), (145, 11), (146, 11), (147, 11), (148, 11), (149, 11), (150, 11)]⟩
def bank1337 : Array TriangleSevenLiftSeed := #[liftSeeds31[6]'(by decide), liftSeeds2[14]'(by decide), liftSeeds19[15]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[16]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[7]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[16]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked1337 : row1337.checked bank1337 = true := by decide +kernel

def row1338 : ShortRow := ⟨35573056015, [5], true, [5434019316512, 7906720907824, 7906846736992, 7906710340105, 7906710340618, 7908254081672], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 0), (44, 3), (160, 0), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank1338 : Array TriangleSevenLiftSeed := #[liftSeeds0[0]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds33[15]'(by decide)]
theorem checked1338 : row1338.checked bank1338 = true := by decide +kernel

def row1339 : ShortRow := ⟨35573056023, [5], true, [4994328748832, 7906720908336, 7906846737504, 7906710340105, 7906710340618, 7908254081672], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 0), (44, 3), (160, 0), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank1339 : Array TriangleSevenLiftSeed := #[liftSeeds3[31]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide)]
theorem checked1339 : row1339.checked bank1339 = true := by decide +kernel

def row1340 : ShortRow := ⟨35573056031, [5], true, [5434019316512, 7906720907824, 7906846736992, 7906710340105, 7906710340618, 7908254081672], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 4), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank1340 : Array TriangleSevenLiftSeed := #[liftSeeds0[0]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds3[31]'(by decide)]
theorem checked1340 : row1340.checked bank1340 = true := by decide +kernel

def row1341 : ShortRow := ⟨35573056047, [5], true, [5434019316512, 7906720907824, 7906846736992, 7906710340105, 7906710340618, 7908254081672], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank1341 : Array TriangleSevenLiftSeed := #[liftSeeds0[0]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds33[15]'(by decide), liftSeeds5[1]'(by decide), liftSeeds8[19]'(by decide)]
theorem checked1341 : row1341.checked bank1341 = true := by decide +kernel

def row1342 : ShortRow := ⟨35573056055, [5], true, [4994328748832, 7906720908336, 7906846737504, 7906710340105, 7906710340618, 7908254081672], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 0), (44, 3), (160, 0), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank1342 : Array TriangleSevenLiftSeed := #[liftSeeds3[31]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide)]
theorem checked1342 : row1342.checked bank1342 = true := by decide +kernel

def row1343 : ShortRow := ⟨35573056279, [5], true, [4994328748832, 7906720908336, 7906846737504, 7906710340105, 7906710340618, 7908254081672], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 0), (44, 3), (160, 0), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank1343 : Array TriangleSevenLiftSeed := #[liftSeeds3[31]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide)]
theorem checked1343 : row1343.checked bank1343 = true := by decide +kernel

def row1344 : ShortRow := ⟨35573056311, [5], true, [4994328748832, 7906720908336, 7906846737504, 7906710340105, 7906710340618, 7908254081672], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 0), (44, 3), (160, 0), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank1344 : Array TriangleSevenLiftSeed := #[liftSeeds3[31]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide)]
theorem checked1344 : row1344.checked bank1344 = true := by decide +kernel

def row1345 : ShortRow := ⟨35573088783, [5], true, [7633042572064, 7906720907824, 7906846736992, 7906710340105, 7906710340618], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 0), (44, 0), (160, 0), (161, 1), (162, 2), (163, 1), (164, 0), (165, 1), (166, 2), (168, 0), (172, 3)]⟩
def bank1345 : Array TriangleSevenLiftSeed := #[liftSeeds0[0]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds32[17]'(by decide)]
theorem checked1345 : row1345.checked bank1345 = true := by decide +kernel

def row1346 : ShortRow := ⟨35573088791, [4], true, [7906711077912, 7906720908336, 4994226144001, 7908356687040, 8053311833348, 7924462814592], [519], [(16, 0), (17, 1), (18, 2), (19, 3), (20, 4), (21, 5), (22, 6), (80, 7), (81, 8), (82, 9), (83, 8), (84, 10), (85, 8), (86, 10), (144, 11), (145, 11), (146, 11), (147, 11), (148, 11), (149, 11), (150, 11), (272, 12), (274, 12), (336, 12), (338, 12)]⟩
def bank1346 : Array TriangleSevenLiftSeed := #[liftSeeds2[0]'(by decide), liftSeeds2[17]'(by decide), liftSeeds3[2]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[20]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[9]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[16]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[7]'(by decide), liftSeeds32[30]'(by decide)]
theorem checked1346 : row1346.checked bank1346 = true := by decide +kernel

def row1347 : ShortRow := ⟨35573088799, [5], true, [7633042572064, 7906720907824, 7906846736992, 7906710340105, 7906710340618], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 0), (44, 3), (160, 0), (161, 1), (162, 2), (163, 1), (164, 4), (165, 1), (166, 2), (168, 5), (172, 5)]⟩
def bank1347 : Array TriangleSevenLiftSeed := #[liftSeeds0[0]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds31[29]'(by decide), liftSeeds8[21]'(by decide), liftSeeds32[13]'(by decide)]
theorem checked1347 : row1347.checked bank1347 = true := by decide +kernel

def row1348 : ShortRow := ⟨35573088815, [5], true, [7633042572064, 7906720907824, 7906846736992, 7906710340105, 7906710340618], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 0), (44, 3), (160, 0), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2), (168, 4), (172, 4)]⟩
def bank1348 : Array TriangleSevenLiftSeed := #[liftSeeds0[0]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds33[15]'(by decide), liftSeeds32[17]'(by decide)]
theorem checked1348 : row1348.checked bank1348 = true := by decide +kernel

def row1349 : ShortRow := ⟨35573088823, [4], true, [7906711077912, 7906720908336, 4994226144001, 7908356687040, 7193249400066, 8053311833348, 7193253578048, 7924462814592], [519], [(16, 0), (17, 1), (18, 2), (19, 3), (20, 4), (21, 5), (22, 6), (80, 7), (81, 8), (82, 9), (83, 8), (84, 10), (85, 8), (86, 10), (144, 11), (145, 11), (146, 11), (147, 11), (148, 11), (149, 11), (150, 11), (272, 12)]⟩
def bank1349 : Array TriangleSevenLiftSeed := #[liftSeeds2[0]'(by decide), liftSeeds2[17]'(by decide), liftSeeds3[2]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[20]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[2]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[16]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[7]'(by decide), liftSeeds32[30]'(by decide)]
theorem checked1349 : row1349.checked bank1349 = true := by decide +kernel

def row1350 : ShortRow := ⟨35573089047, [4], true, [7906711077912, 7906720908336, 4994226144001, 7908356687040, 8053311833348, 7924462814592], [519], [(16, 0), (17, 1), (18, 2), (19, 3), (20, 4), (21, 5), (22, 6), (80, 7), (81, 8), (82, 9), (83, 8), (84, 10), (85, 8), (86, 10), (144, 11), (145, 11), (146, 11), (147, 11), (148, 11), (149, 11), (150, 11), (272, 12), (274, 12), (336, 12), (338, 12)]⟩
def bank1350 : Array TriangleSevenLiftSeed := #[liftSeeds2[0]'(by decide), liftSeeds2[17]'(by decide), liftSeeds3[2]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[20]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[9]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[16]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[7]'(by decide), liftSeeds32[30]'(by decide)]
theorem checked1350 : row1350.checked bank1350 = true := by decide +kernel

def row1351 : ShortRow := ⟨35573089079, [5], true, [7633042572576, 7906720908336, 7906846737504, 7906710340105, 7906710340618], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 3), (44, 4), (160, 5), (161, 1), (162, 2), (163, 1), (164, 5), (165, 1), (166, 2), (168, 6), (172, 6)]⟩
def bank1351 : Array TriangleSevenLiftSeed := #[liftSeeds20[9]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds5[2]'(by decide), liftSeeds31[29]'(by decide), liftSeeds8[21]'(by decide), liftSeeds32[13]'(by decide)]
theorem checked1351 : row1351.checked bank1351 = true := by decide +kernel

def row1352 : ShortRow := ⟨35573090839, [4], true, [7906711077912, 7906720908336, 4994226144001, 7908356687040, 8053311833348, 7924462814592], [519], [(16, 0), (17, 0), (18, 0), (19, 1), (20, 0), (21, 2), (22, 3), (80, 0), (81, 4), (82, 5), (83, 4), (84, 6), (85, 4), (86, 6), (144, 7), (145, 7), (146, 7), (147, 7), (148, 7), (149, 7), (150, 7), (272, 8), (274, 8), (336, 8), (338, 8)]⟩
def bank1352 : Array TriangleSevenLiftSeed := #[liftSeeds1[29]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[16]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[7]'(by decide), liftSeeds32[30]'(by decide)]
theorem checked1352 : row1352.checked bank1352 = true := by decide +kernel

def row1353 : ShortRow := ⟨35573091095, [4], true, [7906711077912, 7906720908336, 4994226144001, 7908356687040, 8053311833348, 7924462814592], [519], [(16, 0), (17, 0), (18, 0), (19, 1), (20, 0), (21, 2), (22, 3), (80, 0), (81, 4), (82, 5), (83, 4), (84, 6), (85, 4), (86, 6), (144, 7), (145, 7), (146, 7), (147, 7), (148, 7), (149, 7), (150, 7), (272, 8), (274, 8), (336, 8), (338, 8)]⟩
def bank1353 : Array TriangleSevenLiftSeed := #[liftSeeds1[29]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[16]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[7]'(by decide), liftSeeds32[30]'(by decide)]
theorem checked1353 : row1353.checked bank1353 = true := by decide +kernel

def row1354 : ShortRow := ⟨35573121551, [5], true, [7633042572064, 7906720907824, 7906846736992, 7906710340105, 7906710340618, 7908254081672], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 0), (44, 3), (160, 0), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank1354 : Array TriangleSevenLiftSeed := #[liftSeeds0[0]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds33[15]'(by decide)]
theorem checked1354 : row1354.checked bank1354 = true := by decide +kernel

def row1355 : ShortRow := ⟨35573121559, [5], true, [4994328748832, 7906720908336, 7906846737504, 7906710340105, 7906710340618, 7908254081672], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 0), (44, 0), (160, 0), (161, 1), (162, 2), (163, 1), (164, 0), (165, 1), (166, 2)]⟩
def bank1355 : Array TriangleSevenLiftSeed := #[liftSeeds3[31]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked1355 : row1355.checked bank1355 = true := by decide +kernel

def row1356 : ShortRow := ⟨35573121567, [5], true, [7633042572064, 7906720907824, 7906846736992, 7906710340105, 7906710340618, 7908254081672], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 3), (44, 3), (160, 3), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank1356 : Array TriangleSevenLiftSeed := #[liftSeeds0[0]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds3[31]'(by decide)]
theorem checked1356 : row1356.checked bank1356 = true := by decide +kernel

def row1357 : ShortRow := ⟨35573121583, [5], true, [7633042572064, 7906720907824, 7906846736992, 7906710340105, 7906710340618, 7908254081672], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank1357 : Array TriangleSevenLiftSeed := #[liftSeeds0[0]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds33[15]'(by decide), liftSeeds22[15]'(by decide), liftSeeds25[15]'(by decide)]
theorem checked1357 : row1357.checked bank1357 = true := by decide +kernel

#print axioms checked1020
#print axioms checked1357

end RamseyC11.CliqueProfiles.SevenBitmap
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length7

open RamseyC9 K6EarCores SixEarExtension

structure SemanticReceipt where
  core : Nat
  excludes : ∀ {n : Nat} {G : Graph n}, MinimalDensityCounterexample G →
    ∀ {f : Fin 9 → Fin n}, AttachmentFrame f →
    (∀ i j, packedGraph core i j = true ↔ G.Adj (f i) (f j)) →
    (¬G.ContainsClique 4) →
    NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 6)) 6 8 → False

def ofCompact (row : SevenBitmap.ShortRow) (seeds : Array TriangleSevenLiftSeed)
    (checked : row.checked seeds = true) : SemanticReceipt :=
  ⟨row.core, by
    intro n G h f F correct noFour absent
    exact row.excluded h seeds F correct noFour absent checked⟩

def ofOriginal (row : LocalLiftReceipt) : SemanticReceipt :=
  ⟨row.record.core, by
    intro n G h f F correct noFour absent
    exact row.record.excluded row.seeds h F correct noFour absent row.checked⟩

theorem semantic_receipt_excludes {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {core : Nat}
    {keys : List Nat} {localRows : List SemanticReceipt}
    (same : localRows.map SemanticReceipt.core = keys.map (fun c => c % 2^36))
    (kept : keys.contains core = true)
    (correct : ∀ i j, packedGraph core i j = true ↔ G.Adj (f i) (f j))
    (noFour : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  have key : core ∈ keys := by simpa using kept
  have member : core % 2^36 ∈ localRows.map SemanticReceipt.core :=
    same.symm ▸ List.mem_map.mpr ⟨core, key, rfl⟩
  obtain ⟨row, _, eq⟩ := List.mem_map.mp member
  obtain ⟨P⟩ := exists_attachmentFrame (fun i : Fin 9 => f i.castSucc)
    (fun i j eq => Fin.castSucc_inj.mp (F.injective eq))
  exact row.excludes h P (by rw [eq]; exact prefixNine correct) noFour absent

end RamseyC11.CliqueProfiles.Ear3Length7
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length7

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def group54_sharedEarTable : Array Nat := #[
  15446009154, 15443060034, 15476483394, 15441831234, 15439587234, 15443056194, 15446009153, 15443060033, 15476483393,
  15441831233, 15443056193, 15693355074, 15693355073, 9757566817, 9757555297, 15389468513, 15389456993, 15695701314,
  15439587233, 15194350914, 15194350913, 10899383617, 14049323154, 14049507474, 14049376914, 14049388434, 14051604114,
  14051419794, 15693334674, 14103831954, 14100882834, 11151041857, 11148092737, 11181516097, 11146863937, 11144619937,
  11148088897, 14300981394, 14301165714, 14623982994, 14671168914, 14584096914, 14052534114, 14052522594, 15389468514,
  15389456994, 14052534113, 14052522593, 11094501217, 11094489697, 14938359954, 14049323393, 9754356097
]

private def localKeys0 : List Nat := []

private def localRows0 : List SemanticReceipt := []

private theorem alignedRows0 :
    localRows0.map SemanticReceipt.core = localKeys0.map (fun c => c % 2^36) := by rfl

private def localPlan0 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group54_sharedEarTable
  accepted := localKeys0.contains
  exactCore := true

private def localIndex0 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound0 : checkSeedIndex localPlan0 localIndex0 = true :=
  index_of_summary_map localPlan0 (by decide +kernel)

private def localTags0 : Array Nat :=
  #[
  46
]

private theorem localCoverage0 :
    indexedCliqueCoverage localPlan0 localIndex0 4432541532679 35182493040639 localTags0 = true := by decide +kernel

theorem localCovered0 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4432541532679 x) (upper : packedSubset x 35182493040639)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan0 localIndex0 localIndexSound0
    localCoverage0 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows0 kept (equal rfl ▸ correct) noClique absent

private def localKeys1 : List Nat := []

private def localRows1 : List SemanticReceipt := []

private theorem alignedRows1 :
    localRows1.map SemanticReceipt.core = localKeys1.map (fun c => c % 2^36) := by rfl

private def localPlan1 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group54_sharedEarTable
  accepted := localKeys1.contains
  exactCore := true

private def localIndex1 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound1 : checkSeedIndex localPlan1 localIndex1 = true :=
  index_of_summary_map localPlan1 (by decide +kernel)

private def localTags1 : Array Nat :=
  #[
  46
]

private theorem localCoverage1 :
    indexedCliqueCoverage localPlan1 localIndex1 4433615274503 35183551865383 localTags1 = true := by decide +kernel

theorem localCovered1 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615274503 x) (upper : packedSubset x 35183551865383)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan1 localIndex1 localIndexSound1
    localCoverage1 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows1 kept (equal rfl ▸ correct) noClique absent

private def localKeys2 : List Nat := [4433615274519, 4433648828951, 4433682383383, 4433715937815, 4435762758167, 4437910241815, 4437943796247, 4437977350679, 4442205209111, 4442238763543, 4442272317975, 4442305872407, 4450795143703, 4450862252567, 4452942627351, 4455090110999, 4459385078295, 4571054227991, 5533126902295, 5533160456727, 5537421869591, 22025801318935, 22030096286231, 22034391253527, 22042981188119, 22047276155415, 22051571122711]

private def localRows2 : List SemanticReceipt := [(ofOriginal (liftPart0_0[0]'(by decide))), (ofOriginal (liftPart21_3[1]'(by decide))), (ofCompact SevenBitmap.row321 SevenBitmap.bank321 SevenBitmap.checked321), (ofCompact SevenBitmap.row414 SevenBitmap.bank414 SevenBitmap.checked414), (ofOriginal (liftPart41_0[4]'(by decide))), (ofOriginal (liftPart41_1[5]'(by decide))), (ofCompact SevenBitmap.row854 SevenBitmap.bank854 SevenBitmap.checked854), (ofCompact SevenBitmap.row856 SevenBitmap.bank856 SevenBitmap.checked856), (ofOriginal (liftPart49_3[2]'(by decide))), (ofCompact SevenBitmap.row1055 SevenBitmap.bank1055 SevenBitmap.checked1055), (ofCompact SevenBitmap.row1058 SevenBitmap.bank1058 SevenBitmap.checked1058), (ofCompact SevenBitmap.row1070 SevenBitmap.bank1070 SevenBitmap.checked1070), (ofOriginal (liftPart53_3[1]'(by decide))), (ofCompact SevenBitmap.row1181 SevenBitmap.bank1181 SevenBitmap.checked1181), (ofCompact SevenBitmap.row1224 SevenBitmap.bank1224 SevenBitmap.checked1224), (ofCompact SevenBitmap.row1227 SevenBitmap.bank1227 SevenBitmap.checked1227), (ofCompact SevenBitmap.row1232 SevenBitmap.bank1232 SevenBitmap.checked1232), (ofOriginal (liftPart0_0[0]'(by decide))), (ofOriginal (liftPart0_0[0]'(by decide))), (ofOriginal (liftPart21_3[1]'(by decide))), (ofOriginal (liftPart41_1[5]'(by decide))), (ofOriginal (liftPart0_0[0]'(by decide))), (ofOriginal (liftPart41_1[5]'(by decide))), (ofOriginal (liftPart49_3[2]'(by decide))), (ofOriginal (liftPart53_3[1]'(by decide))), (ofCompact SevenBitmap.row1227 SevenBitmap.bank1227 SevenBitmap.checked1227), (ofCompact SevenBitmap.row1232 SevenBitmap.bank1232 SevenBitmap.checked1232)]

private theorem alignedRows2 :
    localRows2.map SemanticReceipt.core = localKeys2.map (fun c => c % 2^36) := by rfl

private def localPlan2 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch1[18]'(by decide), batch1[19]'(by decide), batch1[30]'(by decide),
  batch1[40]'(by decide), batch1[41]'(by decide), batch1[48]'(by decide), batch1[63]'(by decide), batch2[0]'(by decide), batch2[2]'(by decide),
  batch2[3]'(by decide), batch2[4]'(by decide), batch2[5]'(by decide), batch2[23]'(by decide), batch2[24]'(by decide), batch2[25]'(by decide),
  batch2[26]'(by decide), batch2[38]'(by decide), batch2[39]'(by decide), batch2[40]'(by decide), batch2[41]'(by decide), batch12[1]'(by decide),
  batch13[50]'(by decide), batch14[11]'(by decide), batch14[12]'(by decide), batch15[37]'(by decide), batch15[54]'(by decide), batch15[55]'(by decide),
  batch15[58]'(by decide), batch17[24]'(by decide), batch17[35]'(by decide), batch17[45]'(by decide), batch17[46]'(by decide), batch18[43]'(by decide)
]
  ears := group54_sharedEarTable
  accepted := localKeys2.contains
  exactCore := true

private def localIndex2 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4435796312599, 3, [0, 3, 4, 9], 26⟩, ⟨4435829867031, 3, [0, 3, 4, 9], 21⟩, ⟨4440057725463, 3, [0, 3, 4, 9], 26⟩,
  ⟨4444352692759, 3, [0, 4, 7], 14⟩, ⟨4446500176407, 3, [0, 3, 7], 19⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571087782423, 2, [0, 3, 5, 8, 9], 19⟩, ⟨4571121336855, 2, [0, 3, 4, 8, 9], 19⟩, ⟨4573201711623, 3, [0, 3, 4, 7], 21⟩,
  ⟨4575349195287, 2, [2, 3, 7, 8, 9], 19⟩, ⟨4579644162583, 2, [0, 3, 7, 8, 9], 19⟩, ⟨4588234097175, 2, [0, 3, 7, 8, 9], 19⟩, ⟨5535274385943, 3, [0, 8, 9], 16⟩, ⟨5541716836887, 2, [5, 7, 8, 9], 16⟩, ⟨5550306771479, 2, [0, 5, 7, 8, 9], 16⟩,
  ⟨5670565855767, 2, [3, 5, 7, 8, 9], 16⟩, ⟨22025834873367, 2, [5, 7, 8, 9], 13⟩, ⟨22027948802583, 3, [0, 4, 9], 21⟩, ⟨22163240272407, 3, [0, 4, 9], 14⟩, ⟨23125312946711, 2, [5, 7, 8, 9], 13⟩, ⟨4435863421463, 3, [0, 6, 7, 8], 26⟩,
  ⟨4438010905111, 3, [3, 4, 5, 6], 27⟩, ⟨4440091279895, 3, [0, 5, 6], 26⟩, ⟨4440124834327, 3, [0, 3, 6, 7], 31⟩, ⟨4444419801623, 3, [0, 4, 6, 7], 30⟩, ⟨4446533730839, 3, [0, 3, 6, 7], 35⟩, ⟨4446567285271, 3, [0, 6, 7, 8], 26⟩,
  ⟨4448647660055, 3, [0, 6, 7], 26⟩, ⟨4453009736215, 3, [2, 6, 7, 8], 24⟩, ⟨4455157219863, 3, [0, 6, 7, 8], 28⟩, ⟨4461532561943, 3, [0, 4, 7], 21⟩, ⟨4463680045591, 3, [0, 5, 6, 7], 23⟩, ⟨5537455424023, 3, [3, 6, 7, 9], 27⟩
]

private theorem localIndexSound2 : checkSeedIndex localPlan2 localIndex2 = true :=
  index_of_summary_map localPlan2 (by decide +kernel)

private def localTags2 : Array Nat :=
  #[
  3927078284404075429324747538668223777602414632341471257, 102683219702805232165204769416725269955461690629424939051, 102683218241303594834301851211791597812027615014146933809, 4118641688536249953008549040916034467282514550180676657,
  3448164749349170096988142092587148470247068689203396652, 393852922217696707503266533261731309621324620730907099173, 4214425582865943753947872057650424779403242880991563778, 3448164658741237591467390858445214230871606651081654319,
  3928588038632111104714611541174516714331685330316820517, 3543948643656562131876641343601646790822220346912669739, 392516431584439190231698943637618528768789640994347221030, 3160818913191761847094135567957620904698592877574098945,
  102683216779801957503398933008106765095744577920380960802, 3927078284404075429324747543578955610056607880939766833, 3262539426637075890865352445946559273424991524278239275, 392516430122937552921850788878376145196340794512030105636,
  3454101369110125619175078474057050309858601404386185217, 3831295851576018959288342646390428755272139714877984773, 392324859478757975988220392433136700533405283592956477481, 102774548963024906628306560865161512910766451884376260644,
  3927078284404075429324747538668298727870332632972791825, 50578339250849093647480786206842657084260329087493210155, 102868831872180991590831212129606719456109349036491931681, 3256601254609073276358442921534167927612171346615796784,
  3448164658739854662753715037604090860645870075208007716, 3928588038633495373383245918843885722234717763401023525, 3262551118404869063158603103095063268093000374853304363, 102774549030841472777038185838571632177890119224062705700,
  3735513418747962489246745541405082344210094340744286224, 393186875067002614467426953147589595167037250919142588456, 3448164749527571294633312948570654839586882027136749568, 3735513418747962489246745536482261420729168341705428995,
  393186875067001574564513642759645251094236939435488378920, 4501769958324537076477600872235381652551101162434596864, 6020017124632747168065021525991042900626133243400211
]

private theorem localCoverage2 :
    indexedCliqueCoverage localPlan2 localIndex2 4433615274519 35183534293527 localTags2 = true := by decide +kernel

theorem localCovered2 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615274519 x) (upper : packedSubset x 35183534293527)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan2 localIndex2 localIndexSound2
    localCoverage2 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows2 kept (equal rfl ▸ correct) noClique absent

private def localKeys3 : List Nat := [4433632051735, 4433665606167, 4433699160599, 4437927019031, 4437994127895, 5533143679511]

private def localRows3 : List SemanticReceipt := [(ofOriginal (liftPart18_3[0]'(by decide))), (ofCompact SevenBitmap.row319 SevenBitmap.bank319 SevenBitmap.checked319), (ofCompact SevenBitmap.row376 SevenBitmap.bank376 SevenBitmap.checked376), (ofCompact SevenBitmap.row833 SevenBitmap.bank833 SevenBitmap.checked833), (ofCompact SevenBitmap.row878 SevenBitmap.bank878 SevenBitmap.checked878), (ofOriginal (liftPart18_3[0]'(by decide)))]

private theorem alignedRows3 :
    localRows3.map SemanticReceipt.core = localKeys3.map (fun c => c % 2^36) := by rfl

private def localPlan3 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch1[17]'(by decide), batch1[39]'(by decide), batch1[47]'(by decide),
  batch1[63]'(by decide), batch2[0]'(by decide), batch2[3]'(by decide), batch2[37]'(by decide), batch8[39]'(by decide), batch11[56]'(by decide),
  batch12[0]'(by decide), batch13[44]'(by decide), batch14[10]'(by decide), batch15[6]'(by decide), batch15[11]'(by decide), batch15[36]'(by decide),
  batch15[53]'(by decide), batch18[32]'(by decide), batch18[42]'(by decide)
]
  ears := group54_sharedEarTable
  accepted := localKeys3.contains
  exactCore := true

private def localIndex3 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4435779535383, 3, [0, 4, 8, 9], 25⟩, ⟨4442221986327, 3, [4, 7, 8, 9], 31⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩,
  ⟨4571087782423, 2, [0, 3, 5, 8, 9], 19⟩, ⟨4571121336855, 2, [0, 3, 4, 8, 9], 19⟩, ⟨4575349195287, 2, [2, 3, 7, 8, 9], 19⟩, ⟨22025818096151, 2, [2, 4, 7, 8, 9], 13⟩, ⟨4433732715031, 3, [4, 5, 6, 8], 15⟩, ⟨4435813089815, 3, [0, 6, 7, 8], 31⟩,
  ⟨4435846644247, 3, [0, 6, 7, 8], 26⟩, ⟨4437960573463, 3, [2, 5, 6, 8], 31⟩, ⟨4440074502679, 3, [0, 5], 25⟩, ⟨4442255540759, 3, [4, 6, 7, 8], 31⟩, ⟨4442289095191, 3, [4, 6, 7, 8], 31⟩, ⟨4444369469975, 3, [0, 4, 7], 25⟩,
  ⟨4446516953623, 3, [4, 7], 25⟩, ⟨5533177233943, 3, [6, 8, 9], 19⟩, ⟨5537438646807, 3, [6, 7, 9], 15⟩
]

private theorem localIndexSound3 : checkSeedIndex localPlan3 localIndex3 = true :=
  index_of_summary_map localPlan3 (by decide +kernel)

private def localTags3 : Array Nat :=
  #[
  3927078284404075429324747538668223777602414632341471257, 102683200703283946863466832768822444644924660557793722411, 3166765762595837294304377676049643672556198276855104561, 102683200703283946863466832767573605216631361705122988066,
  394048909654701615611545973494430943478648091589902664753, 3160818821781012042296209534684654152908937209443319840, 102683200703283946863466832767573605216631361705122988066, 3543948553069548484877932012662094537790679512985568305,
  392511991542464978969703781495031067217552680375256809510, 3448164658739854662753715037587165696249762106562777089, 394140265131610442530053688497606726967410092431718613029, 3256601254607680160239231395407674880091093472538333186,
  392516434507442464914580312676864782655703975465144614948, 325395030998112150241455783677953
]

private theorem localCoverage3 :
    indexedCliqueCoverage localPlan3 localIndex3 4433632051735 35183551070743 localTags3 = true := by decide +kernel

theorem localCovered3 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433632051735 x) (upper : packedSubset x 35183551070743)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan3 localIndex3 localIndexSound3
    localCoverage3 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows3 kept (equal rfl ▸ correct) noClique absent

private def localKeys4 : List Nat := [4433615798807, 4433632576023, 4433649353239, 4437910766103, 4437927543319, 4450795667991, 5533127426583, 5533144203799, 5533160981015, 5537422393879]

private def localRows4 : List SemanticReceipt := [(ofCompact SevenBitmap.row1263 SevenBitmap.bank1263 SevenBitmap.checked1263), (ofCompact SevenBitmap.row247 SevenBitmap.bank247 SevenBitmap.checked247), (ofCompact SevenBitmap.row311 SevenBitmap.bank311 SevenBitmap.checked311), (ofCompact SevenBitmap.row831 SevenBitmap.bank831 SevenBitmap.checked831), (ofCompact SevenBitmap.row852 SevenBitmap.bank852 SevenBitmap.checked852), (ofCompact SevenBitmap.row1149 SevenBitmap.bank1149 SevenBitmap.checked1149), (ofCompact SevenBitmap.row1263 SevenBitmap.bank1263 SevenBitmap.checked1263), (ofCompact SevenBitmap.row247 SevenBitmap.bank247 SevenBitmap.checked247), (ofCompact SevenBitmap.row311 SevenBitmap.bank311 SevenBitmap.checked311), (ofCompact SevenBitmap.row831 SevenBitmap.bank831 SevenBitmap.checked831)]

private theorem alignedRows4 :
    localRows4.map SemanticReceipt.core = localKeys4.map (fun c => c % 2^36) := by rfl

private def localPlan4 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[63]'(by decide), batch1[14]'(by decide), batch1[36]'(by decide),
  batch1[47]'(by decide), batch1[48]'(by decide), batch1[61]'(by decide), batch2[25]'(by decide), batch2[35]'(by decide), batch2[37]'(by decide),
  batch7[46]'(by decide), batch8[33]'(by decide), batch13[41]'(by decide), batch13[48]'(by decide), batch16[62]'(by decide), batch17[32]'(by decide),
  batch18[42]'(by decide)
]
  ears := group54_sharedEarTable
  accepted := localKeys4.contains
  exactCore := true

private def localIndex4 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433682907671, 3, [5, 6, 7, 8], 17⟩, ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩,
  ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054752279, 3, [3, 5, 7, 9], 21⟩, ⟨5550306771479, 2, [0, 5, 7, 8, 9], 16⟩, ⟨22025801843223, 3, [0, 7, 8, 9], 15⟩, ⟨22025818096151, 2, [2, 4, 7, 8, 9], 13⟩,
  ⟨4433666130455, 3, [5, 6, 7, 8], 31⟩, ⟨4433699684887, 3, [5, 6, 7, 8], 31⟩, ⟨4437944320535, 3, [3, 5, 6, 7], 27⟩, ⟨4437977874967, 3, [5, 6, 7, 8], 27⟩, ⟨4450862776855, 2, [3, 5, 6, 7], 22⟩, ⟨4455090635287, 3, [0, 3, 5, 7], 35⟩,
  ⟨5537438646807, 3, [6, 7, 9], 15⟩
]

private theorem localIndexSound4 : checkSeedIndex localPlan4 localIndex4 = true :=
  index_of_summary_map localPlan4 (by decide +kernel)

private def localTags4 : Array Nat :=
  #[
  3831295851576018959288342646390428755272122105245270040, 393276736866266930249738055618531082399940765393240129577, 3927078284404075429324747543578955554716375659585733680, 392803749720418297839232094906465867615577781561685966891,
  393276736866266930249737973774590309751860412690284544033, 393091094095697319377067425008716204191132876366446396464, 3735513418747962489246745536482261420723257354310717440, 3065036388863749528919187723012886991202028742147969027,
  393276736866266930249737973774590309751860412690284544033, 393091094095697319375488966763721616592059605482363487280, 3256601254607680139049144343289611645673875156266061824, 102774549030640766070251410230297810713436283970508881956,
  392899530691722415892879219605379697510542392182692315177, 4501769958324537076477600872235381652551101162167799813, 392420628681667913410978041479981666358130994472972980234, 325474259160423500394264291971080
]

private theorem localCoverage4 :
    indexedCliqueCoverage localPlan4 localIndex4 4433615798807 35183551595031 localTags4 = true := by decide +kernel

theorem localCovered4 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615798807 x) (upper : packedSubset x 35183551595031)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan4 localIndex4 localIndexSound4
    localCoverage4 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows4 kept (equal rfl ▸ correct) noClique absent

private def localKeys5 : List Nat := [4433615536663, 4433616060951, 4433649091095, 4433649615383, 4450795405847, 4450795930135, 5533127164439, 5533127688727, 5533160718871, 5533161243159]

private def localRows5 : List SemanticReceipt := [(ofOriginal (liftPart4_3[0]'(by decide))), (ofCompact SevenBitmap.row1300 SevenBitmap.bank1300 SevenBitmap.checked1300), (ofCompact SevenBitmap.row310 SevenBitmap.bank310 SevenBitmap.checked310), (ofCompact SevenBitmap.row313 SevenBitmap.bank313 SevenBitmap.checked313), (ofCompact SevenBitmap.row1142 SevenBitmap.bank1142 SevenBitmap.checked1142), (ofCompact SevenBitmap.row1164 SevenBitmap.bank1164 SevenBitmap.checked1164), (ofOriginal (liftPart4_3[0]'(by decide))), (ofCompact SevenBitmap.row1300 SevenBitmap.bank1300 SevenBitmap.checked1300), (ofCompact SevenBitmap.row310 SevenBitmap.bank310 SevenBitmap.checked310), (ofCompact SevenBitmap.row313 SevenBitmap.bank313 SevenBitmap.checked313)]

private theorem alignedRows5 :
    localRows5.map SemanticReceipt.core = localKeys5.map (fun c => c % 2^36) := by rfl

private def localPlan5 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[45]'(by decide), batch0[62]'(by decide), batch1[13]'(by decide),
  batch1[14]'(by decide), batch1[26]'(by decide), batch1[35]'(by decide), batch1[36]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide),
  batch1[60]'(by decide), batch2[25]'(by decide), batch2[34]'(by decide), batch2[38]'(by decide), batch6[40]'(by decide), batch7[45]'(by decide),
  batch11[47]'(by decide), batch11[54]'(by decide), batch12[63]'(by decide), batch13[27]'(by decide), batch13[40]'(by decide), batch14[7]'(by decide),
  batch17[21]'(by decide)
]
  ears := group54_sharedEarTable
  accepted := localKeys5.contains
  exactCore := true

private def localIndex5 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433632313879, 3, [4, 7, 8, 9], 30⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435763020311, 3, [0, 7, 8, 9], 20⟩,
  ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩, ⟨4437910503959, 3, [2, 7, 8, 9], 27⟩, ⟨4442205471255, 3, [0, 4, 7], 23⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩,
  ⟨4571054490135, 3, [5, 7, 8, 9], 21⟩, ⟨5550306771479, 2, [0, 5, 7, 8, 9], 16⟩, ⟨22025801581079, 3, [0, 7, 8, 9], 15⟩, ⟨22025834873367, 2, [5, 7, 8, 9], 13⟩, ⟨4433632838167, 3, [0, 4, 5], 30⟩, ⟨4433665868311, 3, [0, 5, 6, 8], 30⟩,
  ⟨4435779797527, 3, [0, 4, 8], 26⟩, ⟨4435796574743, 3, [0, 4, 5], 23⟩, ⟨4437911028247, 3, [3, 4, 5, 7], 43⟩, ⟨4437927281175, 3, [5, 7], 25⟩, ⟨4437944058391, 3, [2, 5, 7, 8], 43⟩, ⟨4440057987607, 3, [0, 4, 7], 25⟩,
  ⟨4452942889495, 3, [0, 4, 5, 7], 30⟩
]

private theorem localIndexSound5 : checkSeedIndex localPlan5 localIndex5 = true :=
  index_of_summary_map localPlan5 (by decide +kernel)

private def localTags5 : Array Nat :=
  #[
  3735513418747962489246745536482261419576510792636825619, 4501769958324537081841325374716481949824300576120832040, 3831295851576018959288664476113009399100463824208138254, 392324862401761250665779657509301088995247856549874040873,
  3160818912611942471906055665955177503130563153934487560, 3160818821779622329042205988955514023680714553954664482, 102683208010792133517981423785997768798046459984785702946, 392324862401761250650015844171233831491632159622441796657,
  2400516531151874331688791735009215215005957643653615627, 394048933038906219548140451361513432074932633595782561818, 3639730985919905678927973802494165374348972149926072324, 4214425582866295270996866659039506874656666845226467367,
  3735513418747962510338178235527335353666533277507125295, 393474217980914961142157070954528037315626327859777830952, 3543948553069548463693038366298236616361883256098394112, 4118641711573271275918745675800228995678812344246796326,
  394240477443561706517434456364485962000078546011968962604, 17661174222854
]

private theorem localCoverage5 :
    indexedCliqueCoverage localPlan5 localIndex5 4433615536663 35183551857175 localTags5 = true := by decide +kernel

theorem localCovered5 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615536663 x) (upper : packedSubset x 35183551857175)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan5 localIndex5 localIndexSound5
    localCoverage5 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows5 kept (equal rfl ▸ correct) noClique absent

private def localKeys6 : List Nat := [4433615282711, 4433615544855, 4442205217303, 4450795151895, 4459385086487]

private def localRows6 : List SemanticReceipt := [(ofOriginal (liftPart1_1[3]'(by decide))), (ofCompact SevenBitmap.row1245 SevenBitmap.bank1245 SevenBitmap.checked1245), (ofCompact SevenBitmap.row1039 SevenBitmap.bank1039 SevenBitmap.checked1039), (ofCompact SevenBitmap.row1126 SevenBitmap.bank1126 SevenBitmap.checked1126), (ofCompact SevenBitmap.row1236 SevenBitmap.bank1236 SevenBitmap.checked1236)]

private theorem alignedRows6 :
    localRows6.map SemanticReceipt.core = localKeys6.map (fun c => c % 2^36) := by rfl

private def localPlan6 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[29]'(by decide), batch0[43]'(by decide), batch0[51]'(by decide),
  batch0[59]'(by decide), batch0[62]'(by decide), batch1[9]'(by decide), batch1[14]'(by decide), batch1[19]'(by decide), batch1[23]'(by decide),
  batch1[35]'(by decide), batch1[36]'(by decide), batch1[47]'(by decide), batch1[59]'(by decide), batch2[24]'(by decide), batch2[25]'(by decide),
  batch2[32]'(by decide), batch6[28]'(by decide), batch6[37]'(by decide), batch7[45]'(by decide), batch8[14]'(by decide), batch8[30]'(by decide),
  batch11[18]'(by decide), batch11[47]'(by decide), batch15[8]'(by decide), batch15[31]'(by decide), batch16[26]'(by decide), batch16[30]'(by decide),
  batch16[59]'(by decide), batch17[18]'(by decide), batch17[21]'(by decide), batch17[24]'(by decide), batch18[39]'(by decide)
]
  ears := group54_sharedEarTable
  accepted := localKeys6.contains
  exactCore := true

private def localIndex6 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615806999, 3, [4, 5, 7, 9], 13⟩, ⟨4433632059927, 3, [0, 4, 8, 9], 24⟩, ⟨4433648837143, 3, [4, 5, 6, 8], 27⟩,
  ⟨4433682391575, 3, [0, 3, 4, 9], 15⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435762766359, 3, [0, 7, 8, 9], 16⟩, ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩, ⟨4435829867031, 3, [0, 3, 4, 9], 21⟩, ⟨4437910250007, 3, [0, 7], 25⟩,
  ⟨4442205471255, 3, [0, 4, 7], 23⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4571054236183, 2, [3, 4, 7, 8, 9], 19⟩, ⟨5541716836887, 2, [5, 7, 8, 9], 16⟩, ⟨5550306771479, 2, [0, 5, 7, 8, 9], 16⟩,
  ⟨22025801327127, 2, [4, 5, 6, 7, 9], 13⟩, ⟨4433632322071, 3, [0, 4, 5, 6], 24⟩, ⟨4433632584215, 3, [4, 5, 8], 28⟩, ⟨4433665868311, 3, [0, 5, 6, 8], 30⟩, ⟨4433682915863, 2, [4, 5, 6, 8], 26⟩, ⟨4433699168791, 3, [0, 4, 6, 8], 27⟩,
  ⟨4435763020311, 3, [0, 4, 7, 9], 29⟩, ⟨4435779797527, 3, [0, 4, 8], 26⟩, ⟨4442272326167, 3, [0, 3, 4, 9], 19⟩, ⟨4444352700951, 3, [0, 4, 6, 7], 25⟩, ⟨4450795414039, 3, [0, 4, 5, 7], 15⟩, ⟨4450795676183, 3, [0, 4, 5, 7], 15⟩,
  ⟨4450862260759, 3, [0, 4, 7, 9], 21⟩, ⟨4452942635543, 3, [0, 4, 7, 9], 25⟩, ⟨4452942889495, 3, [0, 4, 5, 7], 30⟩, ⟨4453009736215, 3, [2, 6, 7, 8], 24⟩, ⟨5535274385943, 3, [1, 7, 9], 17⟩
]

private theorem localIndexSound6 : checkSeedIndex localPlan6 localIndex6 = true :=
  index_of_summary_map localPlan6 (by decide +kernel)

private def localTags6 : Array Nat :=
  #[
  3639730985919905678927973802494165374348972149657763858, 392420628690699715540906689807592520665244278434193473575, 394042984636699874678917147288165464343669782251642556431, 3735513418747962489247067445437840299395813131431248944,
  393761560894827316323946361784938946380957122257190715432, 102683213856798682841593096600737099663178538608515878912, 3543948553069548463693361305208973046546232640906724401, 392324890079729033021148133142998154463495656263020642342,
  3927078284404075429324747538668223777602414632608927771, 3448164749349175520420095126633941788416364151598813190, 3448164658739854683917556805498198142554291691216830501, 3256601254607680139049144347899245924995324010343436298,
  3160818912678849471418760328852673435770995099587313700, 2490341791984616071544142890628468925358390042048069666, 4214425582865943753947872057650424778259874019039772703, 3639730985921287927076915311035121851879750378105999363,
  392324866786266162658509181307789726731311072695839883303, 3065036388862362857052744228587885790362668512039342093, 394042984636699874678917147288165464343669782251376345121, 3831295851576018959288664476116636176559307728912188464,
  393378453086084252934311192546090890977636707301323374633, 2400517992319000484712728591957613081610898931795951648, 57188814653962382602284739315455984861210
]

private theorem localCoverage6 :
    indexedCliqueCoverage localPlan6 localIndex6 4433615282711 35183551865367 localTags6 = true := by decide +kernel

theorem localCovered6 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615282711 x) (upper : packedSubset x 35183551865367)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan6 localIndex6 localIndexSound6
    localCoverage6 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows6 kept (equal rfl ▸ correct) noClique absent

private def localKeys7 : List Nat := [4433615274551, 4433632051767, 4433648828983, 4433682383415, 4433699160631, 4433715937847, 4437910241847, 4437927019063, 4437977350711, 4437994127927, 4442205209143, 4442238763575, 4442272318007, 4442305872439, 4450795143735]

private def localRows7 : List SemanticReceipt := [(ofOriginal (liftPart0_0[2]'(by decide))), (ofCompact SevenBitmap.row221 SevenBitmap.bank221 SevenBitmap.checked221), (ofCompact SevenBitmap.row308 SevenBitmap.bank308 SevenBitmap.checked308), (ofCompact SevenBitmap.row323 SevenBitmap.bank323 SevenBitmap.checked323), (ofCompact SevenBitmap.row378 SevenBitmap.bank378 SevenBitmap.checked378), (ofCompact SevenBitmap.row416 SevenBitmap.bank416 SevenBitmap.checked416), (ofCompact SevenBitmap.row810 SevenBitmap.bank810 SevenBitmap.checked810), (ofCompact SevenBitmap.row835 SevenBitmap.bank835 SevenBitmap.checked835), (ofCompact SevenBitmap.row858 SevenBitmap.bank858 SevenBitmap.checked858), (ofCompact SevenBitmap.row880 SevenBitmap.bank880 SevenBitmap.checked880), (ofCompact SevenBitmap.row1007 SevenBitmap.bank1007 SevenBitmap.checked1007), (ofCompact SevenBitmap.row1057 SevenBitmap.bank1057 SevenBitmap.checked1057), (ofCompact SevenBitmap.row1060 SevenBitmap.bank1060 SevenBitmap.checked1060), (ofCompact SevenBitmap.row1072 SevenBitmap.bank1072 SevenBitmap.checked1072), (ofCompact SevenBitmap.row1120 SevenBitmap.bank1120 SevenBitmap.checked1120)]

private theorem alignedRows7 :
    localRows7.map SemanticReceipt.core = localKeys7.map (fun c => c % 2^36) := by rfl

private def localPlan7 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch1[3]'(by decide), batch1[17]'(by decide), batch1[18]'(by decide),
  batch1[19]'(by decide), batch1[30]'(by decide), batch1[39]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide), batch1[55]'(by decide),
  batch2[10]'(by decide), batch2[27]'(by decide), batch7[38]'(by decide), batch11[56]'(by decide), batch12[0]'(by decide), batch12[1]'(by decide),
  batch13[30]'(by decide), batch13[44]'(by decide), batch13[50]'(by decide), batch14[10]'(by decide), batch14[11]'(by decide), batch14[12]'(by decide),
  batch15[6]'(by decide), batch15[11]'(by decide), batch15[27]'(by decide), batch15[36]'(by decide), batch15[37]'(by decide), batch15[41]'(by decide),
  batch15[53]'(by decide), batch15[54]'(by decide), batch15[55]'(by decide), batch15[58]'(by decide), batch16[54]'(by decide), batch17[25]'(by decide),
  batch17[37]'(by decide), batch17[46]'(by decide), batch53[51]'(by decide)
]
  ears := group54_sharedEarTable
  accepted := localKeys7.contains
  exactCore := true

private def localIndex7 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4435762758199, 3, [0, 7, 8, 9], 20⟩, ⟨4435779535383, 3, [0, 4, 8, 9], 25⟩, ⟨4435796312599, 3, [0, 3, 4, 9], 26⟩,
  ⟨4435829867031, 3, [0, 3, 4, 9], 21⟩, ⟨4440057725463, 3, [0, 3, 4, 9], 26⟩, ⟨4442221986327, 3, [4, 7, 8, 9], 31⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩,
  ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨4433665606199, 3, [4, 5, 8, 9], 15⟩, ⟨4435813089815, 3, [0, 6, 7, 8], 31⟩, ⟨4435846644247, 3, [0, 6, 7, 8], 26⟩, ⟨4435863421463, 3, [0, 6, 7, 8], 26⟩,
  ⟨4437943796279, 3, [2, 5, 8, 9], 31⟩, ⟨4437960573463, 3, [2, 5, 6, 8], 31⟩, ⟨4438010905111, 3, [3, 4, 5, 6], 27⟩, ⟨4440074502679, 3, [0, 5], 25⟩, ⟨4440091279895, 3, [0, 5, 6], 26⟩, ⟨4440124834327, 3, [0, 3, 6, 7], 31⟩,
  ⟨4442255540759, 3, [4, 6, 7, 8], 31⟩, ⟨4442289095191, 3, [4, 6, 7, 8], 31⟩, ⟨4444352692791, 3, [1, 7, 8, 9], 21⟩, ⟨4444369469975, 3, [0, 4, 7], 25⟩, ⟨4444419801623, 3, [0, 4, 6, 7], 30⟩, ⟨4446500176439, 3, [0, 7, 9], 21⟩,
  ⟨4446516953623, 3, [4, 7], 25⟩, ⟨4446533730839, 3, [0, 3, 6, 7], 35⟩, ⟨4446567285271, 3, [0, 6, 7, 8], 26⟩, ⟨4448647660055, 3, [0, 6, 7], 26⟩, ⟨4450862252599, 3, [0, 6, 7, 8], 27⟩, ⟨4455090111031, 3, [2, 7, 8, 9], 27⟩,
  ⟨4459385078327, 3, [0, 7, 8, 9], 27⟩, ⟨4463680045591, 3, [0, 5, 6, 7], 23⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound7 : checkSeedIndex localPlan7 localIndex7 = true :=
  index_of_summary_map localPlan7 (by decide +kernel)

private def localTags7 : Array Nat :=
  #[
  3831295851576018959288342646390428755272122105245270040, 392324860940259613334871547008757721432889562323902726185, 102774549030707668305847002099722417868254229055026823204, 3927078284404075429324747538668298727870614107949502476,
  3454101369245311998160145428199535350053675621994463275, 4214425582865943753947872057650424778259874019306115108, 392324895925735582344739036770303345611432097058086780975, 3454101369065524128778017222860904417329216539939045410,
  3166758455889094580478771522270650892439895278935539749, 3256601254607680160353460896319582009910799017013674018, 102774549030707668305847002099722417868254229055026823204, 3831295851576018959288342651343472806948482879785668620,
  392324860940259613334871547008757721432889562323902726185, 4501769958324537076477600872235381652551101162167799842, 3160818913147171926235242393100853107861471181646336013, 3256601254607680139049468708024385041312082205012656162,
  102774549030707668305847002099722417868254229055026823204, 3831295851576018959288342651314458587277731779592720396, 392324860940259613334871547008757721432889562323902726185, 3448164658739854684021686221034370787121956100935585802,
  3160818821781014764518798428047775175160751424949719045, 102683206549290496187078505582312936081763440328853159970, 3735513418747962489247068237701331739212128827143357489, 393378437010413669575374409777486756460271275617913733160,
  3543948553069548463693038366298161445882879114419507200, 392516424276931003598275462458562835014465418803976536102, 3448164658741240653941193837416838337679029061949263873, 393469798332481617515651379356982320553075323792836132901,
  392324850619183442838620400139917284804297429365886619650, 3831295851576018959288342646390428755272139676225048585, 392324860940259613334871547008757721432889562323902726185, 4214425582865943753947872057650424778259874019307753481,
  393857376942326830106889307323557686613132949239068688431, 4118641688536249953008549040915959535464155373025296410, 393761587202347402308286548574614014535710487434511781902, 4214425582865943753947872057650424778259874019039772703,
  394144718394737546936928579187463536868778443168545574926, 4111
]

private theorem localCoverage7 :
    indexedCliqueCoverage localPlan7 localIndex7 4433615274551 35183551070775 localTags7 = true := by decide +kernel

theorem localCovered7 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615274551 x) (upper : packedSubset x 35183551070775)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan7 localIndex7 localIndexSound7
    localCoverage7 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows7 kept (equal rfl ▸ correct) noClique absent

private def localKeys8 : List Nat := [4433615798839, 4450795668023]

private def localRows8 : List SemanticReceipt := [(ofCompact SevenBitmap.row1265 SevenBitmap.bank1265 SevenBitmap.checked1265), (ofCompact SevenBitmap.row1151 SevenBitmap.bank1151 SevenBitmap.checked1151)]

private theorem alignedRows8 :
    localRows8.map SemanticReceipt.core = localKeys8.map (fun c => c % 2^36) := by rfl

private def localPlan8 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch1[14]'(by decide), batch1[36]'(by decide), batch1[47]'(by decide),
  batch1[48]'(by decide), batch1[55]'(by decide), batch2[10]'(by decide), batch2[27]'(by decide), batch6[32]'(by decide), batch7[17]'(by decide),
  batch7[46]'(by decide), batch8[9]'(by decide), batch8[33]'(by decide), batch12[58]'(by decide), batch13[41]'(by decide), batch13[48]'(by decide),
  batch16[54]'(by decide), batch17[32]'(by decide)
]
  ears := group54_sharedEarTable
  accepted := localKeys8.contains
  exactCore := true

private def localIndex8 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩,
  ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨4433632576055, 3, [5, 7, 8, 9], 28⟩, ⟨4433649353271, 3, [5, 7, 8, 9], 21⟩,
  ⟨4433666130455, 3, [5, 6, 7, 8], 31⟩, ⟨4433682907703, 3, [5, 7, 8, 9], 21⟩, ⟨4433699684887, 3, [5, 6, 7, 8], 31⟩, ⟨4437910766135, 3, [3, 5, 7, 9], 31⟩, ⟨4437944320535, 3, [3, 5, 6, 7], 27⟩, ⟨4437977874967, 3, [5, 6, 7, 8], 27⟩,
  ⟨4450862252599, 3, [0, 6, 7, 8], 27⟩, ⟨4455090635287, 3, [0, 3, 5, 7], 35⟩
]

private theorem localIndexSound8 : checkSeedIndex localPlan8 localIndex8 = true :=
  index_of_summary_map localPlan8 (by decide +kernel)

private def localTags8 : Array Nat :=
  #[
  3831295851576018959288342646390428755272122105245270040, 392324855094253064011239105006584251183456385420017467433, 102774549030618465325052879607156274995163635609002901540, 394144683318830673898891479939609190087068052799988305928,
  393953127222297270918372260186839343556206536619316154372, 393857346250725543922332111426226950957701524093182545923, 392803749720461517421835273170227005738683852179109842947, 6003940383612953859592815405437138251702248115605508
]

private theorem localCoverage8 :
    indexedCliqueCoverage localPlan8 localIndex8 4433615798839 35183551595063 localTags8 = true := by decide +kernel

theorem localCovered8 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615798839 x) (upper : packedSubset x 35183551595063)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan8 localIndex8 localIndexSound8
    localCoverage8 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows8 kept (equal rfl ▸ correct) noClique absent

private def localKeys9 : List Nat := [4433615536695, 4433616060983, 4450795405879, 4450795930167]

private def localRows9 : List SemanticReceipt := [(ofCompact SevenBitmap.row1027 SevenBitmap.bank1027 SevenBitmap.checked1027), (ofCompact SevenBitmap.row1302 SevenBitmap.bank1302 SevenBitmap.checked1302), (ofCompact SevenBitmap.row1144 SevenBitmap.bank1144 SevenBitmap.checked1144), (ofCompact SevenBitmap.row1166 SevenBitmap.bank1166 SevenBitmap.checked1166)]

private theorem alignedRows9 :
    localRows9.map SemanticReceipt.core = localKeys9.map (fun c => c % 2^36) := by rfl

private def localPlan9 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[45]'(by decide), batch0[62]'(by decide), batch1[14]'(by decide),
  batch1[26]'(by decide), batch1[35]'(by decide), batch1[36]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide), batch1[55]'(by decide),
  batch2[10]'(by decide), batch2[27]'(by decide), batch6[40]'(by decide), batch7[12]'(by decide), batch7[45]'(by decide), batch11[18]'(by decide),
  batch11[47]'(by decide), batch12[63]'(by decide), batch13[27]'(by decide), batch13[40]'(by decide), batch14[7]'(by decide), batch17[21]'(by decide),
  batch25[61]'(by decide), batch34[42]'(by decide), batch37[53]'(by decide), batch53[51]'(by decide)
]
  ears := group54_sharedEarTable
  accepted := localKeys9.contains
  exactCore := true

private def localIndex9 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433632313879, 3, [4, 7, 8, 9], 30⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩,
  ⟨4437910503959, 3, [2, 7, 8, 9], 27⟩, ⟨4442205471255, 3, [0, 4, 7], 23⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩,
  ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨4433632838167, 3, [0, 4, 5], 30⟩, ⟨4433649091127, 3, [1, 5, 8, 9], 21⟩, ⟨4433665868311, 3, [0, 5, 6, 8], 30⟩, ⟨4435763020311, 3, [0, 4, 7, 9], 29⟩,
  ⟨4435779797527, 3, [0, 4, 8], 26⟩, ⟨4437911028247, 3, [3, 4, 5, 7], 43⟩, ⟨4437927281175, 3, [5, 7], 25⟩, ⟨4437944058391, 3, [2, 5, 7, 8], 43⟩, ⟨4440057987607, 3, [0, 4, 7], 25⟩, ⟨4452942889495, 3, [0, 4, 5, 7], 30⟩,
  ⟨4433649615415, 3, [5, 7, 8, 9], 35⟩, ⟨4435796574775, 3, [0, 4, 5], 28⟩, ⟨4442205471287, 3, [0, 4, 7], 28⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound9 : checkSeedIndex localPlan9 localIndex9 = true :=
  index_of_summary_map localPlan9 (by decide +kernel)

private def localTags9 : Array Nat :=
  #[
  3735513418747962489246745536482261419576510792636825619, 393378437009610842748227307344391470602455934603698438184, 102683206549290496187078505582312936081763440328853164032, 392324853542186717500426559085100278069287142703674164273,
  394815183732164035038432737435759563127181611346117918756, 394815164732642749056130066945979810887601609345218121750, 392324849157681805507717481931281825611277541918018965525, 3160818821779622307883271851110266562583598623385849865,
  102683206549290496187078505582312936081763440328853159970, 3927078284404075429324747543578955610056607880939570225, 393091092634397554235899684502629015975831359845405818923, 393282654577294318122851685340192977414381802718117564435,
  75817272208050600742920
]

private theorem localCoverage9 :
    indexedCliqueCoverage localPlan9 localIndex9 4433615536695 35183551857207 localTags9 = true := by decide +kernel

theorem localCovered9 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615536695 x) (upper : packedSubset x 35183551857207)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan9 localIndex9 localIndexSound9
    localCoverage9 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows9 kept (equal rfl ▸ correct) noClique absent

private def localKeys10 : List Nat := [4433615282743, 4433615544887, 4442205217335, 4450795151927]

private def localRows10 : List SemanticReceipt := [(ofOriginal (liftPart1_1[5]'(by decide))), (ofCompact SevenBitmap.row1247 SevenBitmap.bank1247 SevenBitmap.checked1247), (ofCompact SevenBitmap.row1041 SevenBitmap.bank1041 SevenBitmap.checked1041), (ofCompact SevenBitmap.row1128 SevenBitmap.bank1128 SevenBitmap.checked1128)]

private theorem alignedRows10 :
    localRows10.map SemanticReceipt.core = localKeys10.map (fun c => c % 2^36) := by rfl

private def localPlan10 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[43]'(by decide), batch0[51]'(by decide), batch0[59]'(by decide),
  batch0[62]'(by decide), batch1[3]'(by decide), batch1[14]'(by decide), batch1[19]'(by decide), batch1[23]'(by decide), batch1[36]'(by decide),
  batch1[47]'(by decide), batch1[55]'(by decide), batch2[10]'(by decide), batch2[27]'(by decide), batch4[19]'(by decide), batch6[28]'(by decide),
  batch7[45]'(by decide), batch8[14]'(by decide), batch8[30]'(by decide), batch11[18]'(by decide), batch14[12]'(by decide), batch15[8]'(by decide),
  batch15[31]'(by decide), batch16[26]'(by decide), batch16[54]'(by decide), batch17[18]'(by decide), batch17[21]'(by decide), batch24[57]'(by decide),
  batch25[50]'(by decide), batch25[54]'(by decide), batch37[53]'(by decide), batch43[35]'(by decide), batch51[15]'(by decide), batch51[39]'(by decide),
  batch53[51]'(by decide)
]
  ears := group54_sharedEarTable
  accepted := localKeys10.contains
  exactCore := true

private def localIndex10 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433632059927, 3, [0, 4, 8, 9], 24⟩, ⟨4433648837143, 3, [4, 5, 6, 8], 27⟩, ⟨4433682391575, 3, [0, 3, 4, 9], 15⟩,
  ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435762758199, 3, [0, 7, 8, 9], 20⟩, ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩, ⟨4435829867031, 3, [0, 3, 4, 9], 21⟩, ⟨4437910250007, 3, [0, 7], 25⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩,
  ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨4433615807031, 3, [4, 5, 7, 9], 15⟩, ⟨4433632322071, 3, [0, 4, 5, 6], 24⟩,
  ⟨4433665868311, 3, [0, 5, 6, 8], 30⟩, ⟨4433682915863, 2, [4, 5, 6, 8], 26⟩, ⟨4433699168791, 3, [0, 4, 6, 8], 27⟩, ⟨4435763020311, 3, [0, 4, 7, 9], 29⟩, ⟨4440124834327, 3, [0, 3, 6, 7], 31⟩, ⟨4442272326167, 3, [0, 3, 4, 9], 19⟩,
  ⟨4444352700951, 3, [0, 4, 6, 7], 25⟩, ⟨4450795414039, 3, [0, 4, 5, 7], 15⟩, ⟨4450862252599, 3, [0, 6, 7, 8], 27⟩, ⟨4452942635543, 3, [0, 4, 7, 9], 25⟩, ⟨4452942889495, 3, [0, 4, 5, 7], 30⟩, ⟨4433632584215, 3, [0, 4, 5], 32⟩,
  ⟨4433649099287, 2, [0, 4, 5, 6, 8], 28⟩, ⟨4433649361431, 2, [4, 5, 6, 8], 28⟩, ⟨4442205471287, 3, [0, 4, 7], 28⟩, ⟨4459385086519, 3, [0, 4, 6, 7], 27⟩, ⟨4435779797527, 3, [0, 4, 5], 30⟩, ⟨4437910250007, 3, [0, 6, 7], 33⟩,
  ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound10 : checkSeedIndex localPlan10 localIndex10 = true :=
  index_of_summary_map localPlan10 (by decide +kernel)

private def localTags10 : Array Nat :=
  #[
  3639730985919905678927973802494165374348972149657763858, 392420628758337875728050069558185866643393746101200224295, 393755641722787520517974957220574781371741268666233131021, 3735513418747962489247067445435422447756583860196934704,
  393569998952219079536086834564664604028796721115857223720, 3454101369289915509165168039269601389107342088433897472, 3735513418747962489246745536482261420724946285774245915, 394815150117916280691820078891449139581760899042737979432,
  393282692575803056832739919560369487720554327486121639970, 392708000902507021495674177418922475519901727914159308832, 3448164749616774275427435441136797712677457893592268825, 394623605713037783527252706923694126112867045147743883267,
  3256601254607680139049144342970383877286703693839994915, 392516427199934278260096875439591828040060060163457220644, 393851418309564425153145142457610808615687026838363508737, 394144695010733654130729340367220184479152630445418483727,
  3543948553069548463693038366298161444731910338169868319, 392516427199934278260091683459649570102288519108500062246, 394713447051301487635971712660382857531472567594591784961, 3160818912656554851302835000566466034832529008144420879,
  2969248110029152922853481041778077317614756854256369698, 57188799076992589716062691452507513749536
]

private theorem localCoverage10 :
    indexedCliqueCoverage localPlan10 localIndex10 4433615282743 35183551865399 localTags10 = true := by decide +kernel

theorem localCovered10 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615282743 x) (upper : packedSubset x 35183551865399)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan10 localIndex10 localIndexSound10
    localCoverage10 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows10 kept (equal rfl ▸ correct) noClique absent

private def localKeys11 : List Nat := []

private def localRows11 : List SemanticReceipt := []

private theorem alignedRows11 :
    localRows11.map SemanticReceipt.core = localKeys11.map (fun c => c % 2^36) := by rfl

private def localPlan11 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group54_sharedEarTable
  accepted := localKeys11.contains
  exactCore := true

private def localIndex11 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound11 : checkSeedIndex localPlan11 localIndex11 = true :=
  index_of_summary_map localPlan11 (by decide +kernel)

private def localTags11 : Array Nat :=
  #[
  45
]

private theorem localCoverage11 :
    indexedCliqueCoverage localPlan11 localIndex11 4433615274511 35183551865391 localTags11 = true := by decide +kernel

theorem localCovered11 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615274511 x) (upper : packedSubset x 35183551865391)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan11 localIndex11 localIndexSound11
    localCoverage11 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows11 kept (equal rfl ▸ correct) noClique absent

private def localKeys12 : List Nat := [4433615274527, 4433648828959, 4433682383391, 4433715937823, 4435762758175, 4437910241823, 4437943796255, 4437977350687, 4442205209119, 4442238763551, 4442272317983, 4442305872415, 4450795143711, 4452942627359, 4455090111007, 4459385078303, 5533126902303, 5533160456735, 5537421869599, 22025801318943, 22030096286239, 22042981188127, 22047276155423]

private def localRows12 : List SemanticReceipt := [(ofOriginal (liftPart0_0[1]'(by decide))), (ofOriginal (liftPart21_3[2]'(by decide))), (ofCompact SevenBitmap.row322 SevenBitmap.bank322 SevenBitmap.checked322), (ofCompact SevenBitmap.row415 SevenBitmap.bank415 SevenBitmap.checked415), (ofCompact SevenBitmap.row804 SevenBitmap.bank804 SevenBitmap.checked804), (ofOriginal (liftPart41_2[0]'(by decide))), (ofCompact SevenBitmap.row855 SevenBitmap.bank855 SevenBitmap.checked855), (ofCompact SevenBitmap.row857 SevenBitmap.bank857 SevenBitmap.checked857), (ofOriginal (liftPart49_3[3]'(by decide))), (ofCompact SevenBitmap.row1056 SevenBitmap.bank1056 SevenBitmap.checked1056), (ofCompact SevenBitmap.row1059 SevenBitmap.bank1059 SevenBitmap.checked1059), (ofCompact SevenBitmap.row1071 SevenBitmap.bank1071 SevenBitmap.checked1071), (ofCompact SevenBitmap.row1119 SevenBitmap.bank1119 SevenBitmap.checked1119), (ofCompact SevenBitmap.row1225 SevenBitmap.bank1225 SevenBitmap.checked1225), (ofCompact SevenBitmap.row1228 SevenBitmap.bank1228 SevenBitmap.checked1228), (ofCompact SevenBitmap.row1233 SevenBitmap.bank1233 SevenBitmap.checked1233), (ofOriginal (liftPart0_0[1]'(by decide))), (ofOriginal (liftPart21_3[2]'(by decide))), (ofOriginal (liftPart41_2[0]'(by decide))), (ofOriginal (liftPart0_0[1]'(by decide))), (ofOriginal (liftPart41_2[0]'(by decide))), (ofCompact SevenBitmap.row1119 SevenBitmap.bank1119 SevenBitmap.checked1119), (ofCompact SevenBitmap.row1228 SevenBitmap.bank1228 SevenBitmap.checked1228)]

private theorem alignedRows12 :
    localRows12.map SemanticReceipt.core = localKeys12.map (fun c => c % 2^36) := by rfl

private def localPlan12 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch1[18]'(by decide), batch1[19]'(by decide), batch1[30]'(by decide),
  batch1[40]'(by decide), batch1[48]'(by decide), batch1[54]'(by decide), batch2[24]'(by decide), batch2[25]'(by decide), batch2[38]'(by decide),
  batch2[39]'(by decide), batch2[41]'(by decide), batch12[1]'(by decide), batch13[50]'(by decide), batch14[11]'(by decide), batch14[12]'(by decide),
  batch15[37]'(by decide), batch15[40]'(by decide), batch15[54]'(by decide), batch15[55]'(by decide), batch15[58]'(by decide), batch16[53]'(by decide),
  batch17[45]'(by decide), batch17[46]'(by decide), batch18[39]'(by decide), batch18[43]'(by decide), batch19[16]'(by decide), batch53[51]'(by decide)
]
  ears := group54_sharedEarTable
  accepted := localKeys12.contains
  exactCore := true

private def localIndex12 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4435796312599, 3, [0, 3, 4, 9], 26⟩, ⟨4435829867031, 3, [0, 3, 4, 9], 21⟩, ⟨4440057725463, 3, [0, 3, 4, 9], 26⟩,
  ⟨4444352692759, 3, [0, 4, 7], 14⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨5541716836887, 2, [5, 7, 8, 9], 16⟩, ⟨5550306771479, 2, [0, 5, 7, 8, 9], 16⟩, ⟨22025834873367, 2, [5, 7, 8, 9], 13⟩,
  ⟨22027948802583, 3, [0, 4, 9], 21⟩, ⟨23125312946711, 2, [5, 7, 8, 9], 13⟩, ⟨4435863421463, 3, [0, 6, 7, 8], 26⟩, ⟨4438010905111, 3, [3, 4, 5, 6], 27⟩, ⟨4440091279895, 3, [0, 5, 6], 26⟩, ⟨4440124834327, 3, [0, 3, 6, 7], 31⟩,
  ⟨4444419801623, 3, [0, 4, 6, 7], 30⟩, ⟨4446500176415, 3, [1, 6, 7], 21⟩, ⟨4446533730839, 3, [0, 3, 6, 7], 35⟩, ⟨4446567285271, 3, [0, 6, 7, 8], 26⟩, ⟨4448647660055, 3, [0, 6, 7], 26⟩, ⟨4450862252575, 3, [2, 6, 7, 8], 23⟩,
  ⟨4461532561943, 3, [0, 4, 7], 21⟩, ⟨4463680045591, 3, [0, 5, 6, 7], 23⟩, ⟨5535274385943, 3, [1, 7, 9], 17⟩, ⟨5537455424023, 3, [3, 6, 7, 9], 27⟩, ⟨22034391253535, 3, [1, 6, 9], 16⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound12 : checkSeedIndex localPlan12 localIndex12 = true :=
  index_of_summary_map localPlan12 (by decide +kernel)

private def localTags12 : Array Nat :=
  #[
  3927078284404075429324747538668223777602414632341471257, 103257892377115204508962885718750395118369693114156449835, 4118641688536249953008549040916034467284484870721635383, 3448164749349168055293940566947905319944274986488758316,
  393182464187712896915553386064426800139099929788581019685, 4214425582865943753947872057650424779403242859516727298, 3448164658741237591441429374152539963603434529365950511, 3928596807775739561323304502132727321665693434947960869,
  3543948643656560770747173659855046602919409562354974763, 392516421354061535428263901476304694844692038162464571430, 3448164658739854683990531647624431043457197050759221249, 394810740699882898383041259045758588232701121197609713701,
  4214425582865943753947872057650424779403242859516727298, 3543948553070931052093193093860635456865037471581995055, 392516419892559898118447222085328792469760305920213450790, 392797815933005318507815000396817496691753218895327531009,
  3639730985919905678927973802494240859571623909914841088, 392420628690788920563425927228695585006353440636456665127, 4214425582865943753947872057650424778259891568542486536, 3256601345752209034439843948388863461409277596596437039,
  103349243559993243406799633961301089461957487159826251812, 392702034961701200433066110304500041521525120101760762937, 3639730985919905678927973802494165375499659421135867904, 4214425582866297312722221728137009077882481633179205671,
  3543948553070933434028223720157529605915841459282182191, 392516419892559898118441708518271262300242833603165618214, 3927078284404075429324747538668223778748316721839869953, 392995311663026533946526889710973835185886634328032280619,
  392324849157681805528850452133688942448326910167249588244, 3927078284404075429324747538668223777602414632609255431, 392995311663026533946526648698903466793771674767335358507, 103257889454111929847157049310124636593054428187806924834,
  1398581873902520624142740834981587790136375
]

private theorem localCoverage12 :
    indexedCliqueCoverage localPlan12 localIndex12 4433615274527 35183534293535 localTags12 = true := by decide +kernel

theorem localCovered12 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615274527 x) (upper : packedSubset x 35183534293535)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan12 localIndex12 localIndexSound12
    localCoverage12 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows12 kept (equal rfl ▸ correct) noClique absent

private def localKeys13 : List Nat := [4433632051743, 4433665606175, 4433699160607, 4437927019039, 4437994127903, 5533143679519]

private def localRows13 : List SemanticReceipt := [(ofOriginal (liftPart18_3[1]'(by decide))), (ofCompact SevenBitmap.row320 SevenBitmap.bank320 SevenBitmap.checked320), (ofCompact SevenBitmap.row377 SevenBitmap.bank377 SevenBitmap.checked377), (ofCompact SevenBitmap.row834 SevenBitmap.bank834 SevenBitmap.checked834), (ofCompact SevenBitmap.row879 SevenBitmap.bank879 SevenBitmap.checked879), (ofOriginal (liftPart18_3[1]'(by decide)))]

private theorem alignedRows13 :
    localRows13.map SemanticReceipt.core = localKeys13.map (fun c => c % 2^36) := by rfl

private def localPlan13 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch1[17]'(by decide), batch1[39]'(by decide), batch1[47]'(by decide),
  batch1[54]'(by decide), batch2[37]'(by decide), batch8[39]'(by decide), batch11[56]'(by decide), batch12[0]'(by decide), batch13[44]'(by decide),
  batch14[10]'(by decide), batch15[6]'(by decide), batch15[11]'(by decide), batch15[36]'(by decide), batch15[53]'(by decide), batch18[32]'(by decide),
  batch18[42]'(by decide), batch53[51]'(by decide)
]
  ears := group54_sharedEarTable
  accepted := localKeys13.contains
  exactCore := true

private def localIndex13 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4435779535383, 3, [0, 4, 8, 9], 25⟩, ⟨4442221986327, 3, [4, 7, 8, 9], 31⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩,
  ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨22025818096151, 2, [2, 4, 7, 8, 9], 13⟩, ⟨4433732715031, 3, [4, 5, 6, 8], 15⟩, ⟨4435813089815, 3, [0, 6, 7, 8], 31⟩, ⟨4435846644247, 3, [0, 6, 7, 8], 26⟩, ⟨4437960573463, 3, [2, 5, 6, 8], 31⟩,
  ⟨4440074502679, 3, [0, 5], 25⟩, ⟨4442255540759, 3, [4, 6, 7, 8], 31⟩, ⟨4442289095191, 3, [4, 6, 7, 8], 31⟩, ⟨4444369469975, 3, [0, 4, 7], 25⟩, ⟨4446516953623, 3, [4, 7], 25⟩, ⟨5533177233943, 3, [6, 8, 9], 19⟩,
  ⟨5537438646807, 3, [6, 7, 9], 15⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound13 : checkSeedIndex localPlan13 localIndex13 = true :=
  index_of_summary_map localPlan13 (by decide +kernel)

private def localTags13 : Array Nat :=
  #[
  3927078284404075429324747538668223777602414632341471257, 103257883608105380523545376496641398821813237684099612715, 3166765762595837294304377676049643673407941556381549623, 103257883608105380523545376495385305727922349564076752930,
  392324853632751426664629489205636631787462095598609040439, 2975214050833574042671385294728845544713968322129956869, 4501769958324537076477600872235381652551101162167795744, 3256601345551504029023364966078684209175663307876864007,
  103349243627408396141957707718163565800173483992405049380, 3160818821779622329073359057049633140893846366428791865, 103257883608105380523545376495385305727922349564076752930, 3065036479828491575691783370169913711264546409682109495,
  392995323264497227561934936056365956740142643223201972257, 5999555811802128384107445035942114682760102996804662
]

private theorem localCoverage13 :
    indexedCliqueCoverage localPlan13 localIndex13 4433632051743 35183551070751 localTags13 = true := by decide +kernel

theorem localCovered13 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433632051743 x) (upper : packedSubset x 35183551070751)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan13 localIndex13 localIndexSound13
    localCoverage13 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows13 kept (equal rfl ▸ correct) noClique absent

private def localKeys14 : List Nat := [4433615798815, 4433632576031, 4433649353247, 4437910766111, 4437927543327, 4450795667999, 5533127426591, 5533144203807, 5533160981023, 5537422393887, 5537439171103]

private def localRows14 : List SemanticReceipt := [(ofCompact SevenBitmap.row1264 SevenBitmap.bank1264 SevenBitmap.checked1264), (ofCompact SevenBitmap.row265 SevenBitmap.bank265 SevenBitmap.checked265), (ofCompact SevenBitmap.row312 SevenBitmap.bank312 SevenBitmap.checked312), (ofCompact SevenBitmap.row832 SevenBitmap.bank832 SevenBitmap.checked832), (ofCompact SevenBitmap.row853 SevenBitmap.bank853 SevenBitmap.checked853), (ofCompact SevenBitmap.row1150 SevenBitmap.bank1150 SevenBitmap.checked1150), (ofCompact SevenBitmap.row1264 SevenBitmap.bank1264 SevenBitmap.checked1264), (ofCompact SevenBitmap.row265 SevenBitmap.bank265 SevenBitmap.checked265), (ofCompact SevenBitmap.row312 SevenBitmap.bank312 SevenBitmap.checked312), (ofCompact SevenBitmap.row832 SevenBitmap.bank832 SevenBitmap.checked832), (ofCompact SevenBitmap.row853 SevenBitmap.bank853 SevenBitmap.checked853)]

private theorem alignedRows14 :
    localRows14.map SemanticReceipt.core = localKeys14.map (fun c => c % 2^36) := by rfl

private def localPlan14 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch1[14]'(by decide), batch1[36]'(by decide), batch1[47]'(by decide),
  batch1[48]'(by decide), batch1[54]'(by decide), batch2[25]'(by decide), batch2[35]'(by decide), batch2[37]'(by decide), batch2[38]'(by decide),
  batch2[41]'(by decide), batch7[46]'(by decide), batch8[8]'(by decide), batch8[33]'(by decide), batch13[41]'(by decide), batch13[48]'(by decide),
  batch16[53]'(by decide), batch17[32]'(by decide), batch53[51]'(by decide)
]
  ears := group54_sharedEarTable
  accepted := localKeys14.contains
  exactCore := true

private def localIndex14 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩,
  ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨5550306771479, 2, [0, 5, 7, 8, 9], 16⟩, ⟨22025801843223, 3, [0, 7, 8, 9], 15⟩, ⟨22025818096151, 2, [2, 4, 7, 8, 9], 13⟩, ⟨22025834873367, 2, [5, 7, 8, 9], 13⟩,
  ⟨23125312946711, 2, [5, 7, 8, 9], 13⟩, ⟨4433666130455, 3, [5, 6, 7, 8], 31⟩, ⟨4433682907679, 3, [5, 6, 7, 8], 21⟩, ⟨4433699684887, 3, [5, 6, 7, 8], 31⟩, ⟨4437944320535, 3, [3, 5, 6, 7], 27⟩, ⟨4437977874967, 3, [5, 6, 7, 8], 27⟩,
  ⟨4450862252575, 3, [2, 6, 7, 8], 23⟩, ⟨4455090635287, 3, [0, 3, 5, 7], 35⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound14 : checkSeedIndex localPlan14 localIndex14 = true :=
  index_of_summary_map localPlan14 (by decide +kernel)

private def localTags14 : Array Nat :=
  #[
  3831295851576018959288342646390428755272122105245270040, 393180955894962812196090659404710416698021563460706041897, 3927078284404075429324747543578955536269631585876182070, 392707968749091879040386167514906528724662495153828397099,
  393180955894962812196090577085393415427884241495148068897, 392995313124393201323451182259126843861456563336373535798, 394048902347504255100045552622352774824611136244292980736, 3735513418747962489246745536482261419576528290601570308,
  4501769958324537081872479631230621372083435969486323752, 27590910522499478256873387835753762296557066560219385867, 3927078284404075429324747538668223777602414632341471257, 103257887992610292516254131107695896970662859601850662955,
  3639730985919905678928296107579676566902095874072117920, 4214425582866297312722221648908846563618144039635255335, 393761563817875188748739776852159473130247670936690622511, 4109
]

private theorem localCoverage14 :
    indexedCliqueCoverage localPlan14 localIndex14 4433615798815 35183551595039 localTags14 = true := by decide +kernel

theorem localCovered14 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615798815 x) (upper : packedSubset x 35183551595039)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan14 localIndex14 localIndexSound14
    localCoverage14 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows14 kept (equal rfl ▸ correct) noClique absent

private def localKeys15 : List Nat := [4433615536671, 4433616060959, 4433649091103, 4433649615391, 4450795405855, 4450795930143, 5533127164447, 5533127688735, 5533160718879, 5533161243167]

private def localRows15 : List SemanticReceipt := [(ofOriginal (liftPart4_3[1]'(by decide))), (ofCompact SevenBitmap.row1301 SevenBitmap.bank1301 SevenBitmap.checked1301), (ofOriginal (liftPart22_0[0]'(by decide))), (ofCompact SevenBitmap.row314 SevenBitmap.bank314 SevenBitmap.checked314), (ofCompact SevenBitmap.row1143 SevenBitmap.bank1143 SevenBitmap.checked1143), (ofCompact SevenBitmap.row1165 SevenBitmap.bank1165 SevenBitmap.checked1165), (ofOriginal (liftPart4_3[1]'(by decide))), (ofCompact SevenBitmap.row1301 SevenBitmap.bank1301 SevenBitmap.checked1301), (ofOriginal (liftPart22_0[0]'(by decide))), (ofCompact SevenBitmap.row314 SevenBitmap.bank314 SevenBitmap.checked314)]

private theorem alignedRows15 :
    localRows15.map SemanticReceipt.core = localKeys15.map (fun c => c % 2^36) := by rfl

private def localPlan15 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[45]'(by decide), batch0[62]'(by decide), batch1[14]'(by decide),
  batch1[26]'(by decide), batch1[35]'(by decide), batch1[36]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide), batch1[54]'(by decide),
  batch2[25]'(by decide), batch2[34]'(by decide), batch2[38]'(by decide), batch2[41]'(by decide), batch6[40]'(by decide), batch7[45]'(by decide),
  batch11[18]'(by decide), batch11[47]'(by decide), batch12[63]'(by decide), batch13[27]'(by decide), batch13[40]'(by decide), batch14[7]'(by decide),
  batch17[21]'(by decide), batch34[41]'(by decide), batch37[52]'(by decide), batch53[51]'(by decide), batch53[56]'(by decide)
]
  ears := group54_sharedEarTable
  accepted := localKeys15.contains
  exactCore := true

private def localIndex15 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433632313879, 3, [4, 7, 8, 9], 30⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩,
  ⟨4437910503959, 3, [2, 7, 8, 9], 27⟩, ⟨4442205471255, 3, [0, 4, 7], 23⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩,
  ⟨5550306771479, 2, [0, 5, 7, 8, 9], 16⟩, ⟨22025801581079, 3, [0, 7, 8, 9], 15⟩, ⟨22025834873367, 2, [5, 7, 8, 9], 13⟩, ⟨23125312946711, 2, [5, 7, 8, 9], 13⟩, ⟨4433632838167, 3, [0, 4, 5], 30⟩, ⟨4433665868311, 3, [0, 5, 6, 8], 30⟩,
  ⟨4435763020311, 3, [0, 4, 7, 9], 29⟩, ⟨4435779797527, 3, [0, 4, 8], 26⟩, ⟨4437911028247, 3, [3, 4, 5, 7], 43⟩, ⟨4437927281175, 3, [5, 7], 25⟩, ⟨4437944058391, 3, [2, 5, 7, 8], 43⟩, ⟨4440057987607, 3, [0, 4, 7], 25⟩,
  ⟨4452942889495, 3, [0, 4, 5, 7], 30⟩, ⟨4435796574751, 3, [1, 4, 5], 28⟩, ⟨4442205471263, 3, [1, 4, 7], 28⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨22025801843223, 3, [4, 5, 7, 9], 19⟩
]

private theorem localIndexSound15 : checkSeedIndex localPlan15 localIndex15 = true :=
  index_of_summary_map localPlan15 (by decide +kernel)

private def localTags15 : Array Nat :=
  #[
  3735513418747962489246745536482261419576510792636825619, 4501769958324537081872479631235457075361894486185148456, 3831295851576018959288664476111800473280849220803629069, 392324860940259613334871547484133950073393275660214665257,
  3160818913013355885474414585644285585962959091003363335, 3160818821779622329042205988977274688433777934933950498, 103257892377115204508962885717494302025620467499672010786, 392324860940259613319144080224069182826706348505748276279,
  3448164658739854662753715032651121353407931895747579914, 2969248110027757084641484161565750958476478437092495363, 4501769958324537076477600872235381652551101162167795744, 392420628681667915452692689972109640935831768131423309837,
  395000794349741055215391114180134407583431494203007307787, 2496297502076882779502791944032710002620391163424080950, 4214425582865943753947872057650424778259874019039772703, 394905926833107392428221187503229421292008972188423946287,
  1399262381522523188290336823263409226846209
]

private theorem localCoverage15 :
    indexedCliqueCoverage localPlan15 localIndex15 4433615536671 35183551857183 localTags15 = true := by decide +kernel

theorem localCovered15 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615536671 x) (upper : packedSubset x 35183551857183)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan15 localIndex15 localIndexSound15
    localCoverage15 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows15 kept (equal rfl ▸ correct) noClique absent

private def localKeys16 : List Nat := [4433615282719, 4433615544863, 4442205217311, 4450795151903]

private def localRows16 : List SemanticReceipt := [(ofOriginal (liftPart1_1[4]'(by decide))), (ofCompact SevenBitmap.row1246 SevenBitmap.bank1246 SevenBitmap.checked1246), (ofCompact SevenBitmap.row1040 SevenBitmap.bank1040 SevenBitmap.checked1040), (ofCompact SevenBitmap.row1127 SevenBitmap.bank1127 SevenBitmap.checked1127)]

private theorem alignedRows16 :
    localRows16.map SemanticReceipt.core = localKeys16.map (fun c => c % 2^36) := by rfl

private def localPlan16 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[43]'(by decide), batch0[51]'(by decide), batch0[59]'(by decide),
  batch0[62]'(by decide), batch1[14]'(by decide), batch1[19]'(by decide), batch1[23]'(by decide), batch1[36]'(by decide), batch1[47]'(by decide),
  batch1[54]'(by decide), batch2[24]'(by decide), batch2[25]'(by decide), batch2[32]'(by decide), batch4[18]'(by decide), batch6[28]'(by decide),
  batch7[45]'(by decide), batch8[14]'(by decide), batch8[30]'(by decide), batch11[0]'(by decide), batch11[18]'(by decide), batch14[12]'(by decide),
  batch15[8]'(by decide), batch15[31]'(by decide), batch16[26]'(by decide), batch16[53]'(by decide), batch17[18]'(by decide), batch17[21]'(by decide),
  batch17[24]'(by decide), batch24[57]'(by decide), batch25[50]'(by decide), batch25[54]'(by decide), batch37[52]'(by decide), batch43[34]'(by decide),
  batch51[15]'(by decide), batch51[39]'(by decide), batch53[51]'(by decide)
]
  ears := group54_sharedEarTable
  accepted := localKeys16.contains
  exactCore := true

private def localIndex16 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433632059927, 3, [0, 4, 8, 9], 24⟩, ⟨4433648837143, 3, [4, 5, 6, 8], 27⟩, ⟨4433682391575, 3, [0, 3, 4, 9], 15⟩,
  ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩, ⟨4435829867031, 3, [0, 3, 4, 9], 21⟩, ⟨4437910250007, 3, [0, 7], 25⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩,
  ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨5541716836887, 2, [5, 7, 8, 9], 16⟩, ⟨5550306771479, 2, [0, 5, 7, 8, 9], 16⟩, ⟨22025801327127, 2, [4, 5, 6, 7, 9], 13⟩, ⟨4433615807007, 3, [4, 5, 7, 9], 15⟩, ⟨4433632322071, 3, [0, 4, 5, 6], 24⟩,
  ⟨4433665868311, 3, [0, 5, 6, 8], 30⟩, ⟨4433682915863, 2, [4, 5, 6, 8], 26⟩, ⟨4433699168791, 3, [0, 4, 6, 8], 27⟩, ⟨4435762766367, 3, [1, 7, 8, 9], 20⟩, ⟨4435763020311, 3, [0, 4, 7, 9], 29⟩, ⟨4440124834327, 3, [0, 3, 6, 7], 31⟩,
  ⟨4442272326167, 3, [0, 3, 4, 9], 19⟩, ⟨4444352700951, 3, [0, 4, 6, 7], 25⟩, ⟨4450795414039, 3, [0, 4, 5, 7], 15⟩, ⟨4450862252575, 3, [2, 6, 7, 8], 23⟩, ⟨4452942635543, 3, [0, 4, 7, 9], 25⟩, ⟨4452942889495, 3, [0, 4, 5, 7], 30⟩,
  ⟨4453009736215, 3, [2, 6, 7, 8], 24⟩, ⟨4433632584215, 3, [0, 4, 5], 32⟩, ⟨4433649099287, 2, [0, 4, 5, 6, 8], 28⟩, ⟨4433649361431, 2, [4, 5, 6, 8], 28⟩, ⟨4442205471263, 3, [1, 4, 7], 28⟩, ⟨4459385086495, 3, [1, 4, 6, 7], 27⟩,
  ⟨4435779797527, 3, [0, 4, 5], 30⟩, ⟨4437910250007, 3, [0, 6, 7], 33⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound16 : checkSeedIndex localPlan16 localIndex16 = true :=
  index_of_summary_map localPlan16 (by decide +kernel)

private def localTags16 : Array Nat :=
  #[
  3639730985919905678927973802494165374348972149657763858, 392420628690811221308624697992397701459833335029676113959, 393755641722787520517974957220574781371741268666233131020, 3735513418747962489247067445434213521936969231022621750,
  393474217980914961142188225211049430292803151028191559720, 3454101369267619527919774309266554158079197767388041216, 3735513418747962489246745536482261420724664815092502556, 394910931089198098000268704975407496146384003249048453160,
  393186924758013674416936419941855158334099015578872447010, 392708002364030960932905093850273326367871873435952021536, 3448164749594473530228904817995261994404809532086288409, 394719385222840264249997185409206187720559915207676137475,
  3256601254607680139049144342970383877286703693839994917, 392512001773110246798945939946398358224960076759362240548, 393851418309564425153145142457610808615687026838363443201, 394144693549209715714345524540227190103851505575857098767,
  3543948553069548463693038366298161444731910338169999393, 392512001773110246798940747966456100287188535704405082150, 394809228022605605689619109349579751855448738789728194561, 3160818912634254786669038140073694765938246089820213263,
  2969248110029153603418215042112538217159005612059918370, 57188799076992592133951224732863235686432
]

private theorem localCoverage16 :
    indexedCliqueCoverage localPlan16 localIndex16 4433615282719 35183551865375 localTags16 = true := by decide +kernel

theorem localCovered16 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615282719 x) (upper : packedSubset x 35183551865375)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan16 localIndex16 localIndexSound16
    localCoverage16 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows16 kept (equal rfl ▸ correct) noClique absent

private def localKeys17 : List Nat := []

private def localRows17 : List SemanticReceipt := []

private theorem alignedRows17 :
    localRows17.map SemanticReceipt.core = localKeys17.map (fun c => c % 2^36) := by rfl

private def localPlan17 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group54_sharedEarTable
  accepted := localKeys17.contains
  exactCore := true

private def localIndex17 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound17 : checkSeedIndex localPlan17 localIndex17 = true :=
  index_of_summary_map localPlan17 (by decide +kernel)

private def localTags17 : Array Nat :=
  #[
  63
]

private theorem localCoverage17 :
    indexedCliqueCoverage localPlan17 localIndex17 4433615274559 35183551865407 localTags17 = true := by decide +kernel

theorem localCovered17 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615274559 x) (upper : packedSubset x 35183551865407)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan17 localIndex17 localIndexSound17
    localCoverage17 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows17 kept (equal rfl ▸ correct) noClique absent

private def localKeys18 : List Nat := []

private def localRows18 : List SemanticReceipt := []

private theorem alignedRows18 :
    localRows18.map SemanticReceipt.core = localKeys18.map (fun c => c % 2^36) := by rfl

private def localPlan18 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group54_sharedEarTable
  accepted := localKeys18.contains
  exactCore := true

private def localIndex18 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound18 : checkSeedIndex localPlan18 localIndex18 = true :=
  index_of_summary_map localPlan18 (by decide +kernel)

private def localTags18 : Array Nat :=
  #[
  46
]

private theorem localCoverage18 :
    indexedCliqueCoverage localPlan18 localIndex18 4433615274759 35183551865639 localTags18 = true := by decide +kernel

theorem localCovered18 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615274759 x) (upper : packedSubset x 35183551865639)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan18 localIndex18 localIndexSound18
    localCoverage18 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows18 kept (equal rfl ▸ correct) noClique absent

private def localKeys19 : List Nat := [4433615274775, 4433615536919, 4433615799063, 4433632051991, 4435762758423, 4450795668247, 4571054228247]

private def localRows19 : List SemanticReceipt := [(ofOriginal (liftPart0_0[5]'(by decide))), (ofCompact SevenBitmap.row1028 SevenBitmap.bank1028 SevenBitmap.checked1028), (ofCompact SevenBitmap.row1268 SevenBitmap.bank1268 SevenBitmap.checked1268), (ofCompact SevenBitmap.row222 SevenBitmap.bank222 SevenBitmap.checked222), (ofCompact SevenBitmap.row805 SevenBitmap.bank805 SevenBitmap.checked805), (ofCompact SevenBitmap.row1153 SevenBitmap.bank1153 SevenBitmap.checked1153), (ofOriginal (liftPart0_0[5]'(by decide)))]

private theorem alignedRows19 :
    localRows19.map SemanticReceipt.core = localKeys19.map (fun c => c % 2^36) := by rfl

private def localPlan19 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[10]'(by decide), batch0[47]'(by decide), batch0[51]'(by decide),
  batch0[58]'(by decide), batch0[62]'(by decide), batch1[14]'(by decide), batch1[18]'(by decide), batch1[22]'(by decide), batch1[23]'(by decide),
  batch1[32]'(by decide), batch1[35]'(by decide), batch1[36]'(by decide), batch1[43]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide),
  batch1[59]'(by decide), batch1[60]'(by decide), batch1[61]'(by decide), batch1[63]'(by decide), batch2[0]'(by decide), batch2[2]'(by decide),
  batch2[3]'(by decide), batch2[4]'(by decide), batch2[5]'(by decide), batch2[13]'(by decide), batch2[29]'(by decide), batch3[63]'(by decide),
  batch4[21]'(by decide), batch4[33]'(by decide), batch6[4]'(by decide), batch6[25]'(by decide), batch6[34]'(by decide), batch7[14]'(by decide),
  batch7[39]'(by decide), batch7[54]'(by decide), batch8[11]'(by decide), batch8[29]'(by decide), batch11[2]'(by decide), batch11[18]'(by decide),
  batch11[42]'(by decide), batch11[54]'(by decide), batch11[58]'(by decide), batch12[55]'(by decide), batch13[25]'(by decide), batch13[33]'(by decide),
  batch14[2]'(by decide), batch14[27]'(by decide), batch14[60]'(by decide), batch15[29]'(by decide), batch15[44]'(by decide), batch16[10]'(by decide),
  batch16[25]'(by decide), batch16[56]'(by decide), batch17[15]'(by decide), batch17[27]'(by decide), batch17[39]'(by decide), batch25[62]'(by decide),
  batch38[42]'(by decide), batch53[51]'(by decide)
]
  ears := group54_sharedEarTable
  accepted := localKeys19.contains
  exactCore := true

private def localIndex19 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615282967, 3, [0, 4, 8, 9], 16⟩, ⟨4433648829207, 3, [0, 3, 8, 9], 19⟩, ⟨4433648837143, 3, [4, 5, 6, 8], 27⟩,
  ⟨4433682383639, 3, [0, 3, 8, 9], 19⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩, ⟨4435796312599, 3, [0, 3, 4, 9], 26⟩, ⟨4437910242071, 3, [0, 3, 8, 9], 19⟩, ⟨4437910250007, 3, [0, 7], 25⟩,
  ⟨4442205209367, 3, [0, 3, 8, 9], 19⟩, ⟨4442205471255, 3, [0, 4, 7], 23⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450795143959, 3, [0, 3, 7, 8], 13⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩,
  ⟨4571054236183, 2, [3, 4, 7, 8, 9], 19⟩, ⟨4571054490135, 3, [5, 7, 8, 9], 21⟩, ⟨4571054752279, 3, [3, 5, 7, 9], 21⟩, ⟨4571087782423, 2, [0, 3, 5, 8, 9], 19⟩, ⟨4571121336855, 2, [0, 3, 4, 8, 9], 19⟩, ⟨4573201711623, 3, [0, 3, 4, 7], 21⟩,
  ⟨4575349195287, 2, [2, 3, 7, 8, 9], 19⟩, ⟨4579644162583, 2, [0, 3, 7, 8, 9], 19⟩, ⟨4588234097175, 2, [0, 3, 7, 8, 9], 19⟩, ⟨5533126902551, 3, [0, 3, 8, 9], 21⟩, ⟨22025801319191, 3, [0, 3, 8, 9], 21⟩, ⟨4433615545111, 3, [0, 4, 5, 8], 37⟩,
  ⟨4433615807255, 2, [1, 3, 4, 5, 8], 29⟩, ⟨4433616061207, 3, [5, 7, 8, 9], 15⟩, ⟨4433632060183, 3, [1, 3, 4, 8], 29⟩, ⟨4433632314135, 3, [4, 7, 8], 30⟩, ⟨4433632576279, 3, [5, 6, 7, 8], 31⟩, ⟨4433649091351, 3, [0, 5, 8, 9], 23⟩,
  ⟨4433665606423, 3, [0, 3, 6, 8], 31⟩, ⟨4433682391831, 2, [1, 3, 4, 8, 9], 21⟩, ⟨4433682907927, 3, [3, 5, 6, 8], 25⟩, ⟨4433699160855, 3, [3, 4, 8, 9], 27⟩, ⟨4435762766615, 3, [0, 4, 8], 26⟩, ⟨4435763020311, 3, [0, 4, 7, 9], 29⟩,
  ⟨4435779535639, 3, [0, 7, 8], 26⟩, ⟨4435796574743, 3, [0, 4, 5], 23⟩, ⟨4435829867287, 3, [0, 6, 7, 8], 31⟩, ⟨4437910504215, 2, [0, 3, 5, 7, 8], 24⟩, ⟨4437927019287, 3, [2, 5, 6, 8], 43⟩, ⟨4437943796503, 3, [0, 3, 5, 8], 27⟩,
  ⟨4440057725719, 3, [0, 3, 7, 8], 26⟩, ⟨4442205217559, 2, [1, 3, 4, 8, 9], 21⟩, ⟨4442221986583, 2, [1, 3, 4, 6, 8], 23⟩, ⟨4443278951191, 3, [0, 3, 8, 9], 26⟩, ⟨4446500176663, 3, [0, 3, 7, 8], 35⟩, ⟨4450795152151, 2, [1, 3, 4, 7, 8], 22⟩,
  ⟨4450795406103, 3, [0, 5, 7, 8], 29⟩, ⟨4450862252823, 2, [0, 3, 6, 7, 8], 22⟩, ⟨4451868885783, 3, [0, 3, 7, 8], 26⟩, ⟨4455090111255, 3, [0, 3, 7, 8], 27⟩, ⟨4459385078551, 3, [0, 3, 7, 8], 37⟩, ⟨4433649615639, 3, [0, 3, 5, 8], 33⟩,
  ⟨4442272326423, 2, [1, 3, 4, 6, 8], 24⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound19 : checkSeedIndex localPlan19 localIndex19 = true :=
  index_of_summary_map localPlan19 (by decide +kernel)

private def localTags19 : Array Nat :=
  #[
  3543948553069548463693038366298161444731910337900707853, 392516446199455563561897119966713348173138671087902982182, 394906512902043393424597833509012687363337003196406435841, 393755637338260307099497745768413914291710855643226247170,
  393468284193680384044929125018181319452074339865189158940, 397305538677126776087073487178657234951920496688588918809, 4501769958324537076477600872235381652551101162167795744, 397203740612996150598664596633800348568157091337430110236,
  392324877016887745792961119306627615581102624974881427456, 3256601346465832880865516044942254713010461451992830007, 2969248201796726901273487302923854408650658578541379620, 3543948553070936836851893959511828790035882161148592160,
  393180939818221790701303095810409484957364724909234978854, 3256601254607680160426154399209444917125492694412496896, 3639730985919905700112866973508466065808886805150629924, 2969248110029157687019500679980554132073256595600179239,
  4501769958324537076477600872235381652551101162167795744, 396347712888682619448283175190109236806216725927845433372, 395773021214762170391676791078363369448549672665225363487, 3831295851576018959288342646390428755272122105245270040,
  392324874093774349313075695294799238570565857777877188649, 102774549031042179483824961446845453642343954477616529444, 393276723712596086673209080505181551510219128960580718619, 3065036388863750890167755775881937676013946429016117249,
  396826570976414885091661480104946171415712111516511764513, 3448164658739854662753715032651046163324477152436424712, 394906512902043393424597833509012687363337003196406431781, 396245930899953568418019789706248943588913338532929540098,
  3256601254607680139049467440394336920954652581510385664, 396437489919536228799362994706524048022088920220085452836, 2490341791984625599367342620914324626330340867147173905, 395288131417579956796268554048569949572966863761267752991,
  392995323355864764590036635670043121146723005282741453872, 3448164658739854662753715032651046163324459491782627387, 3262616885978552016331224561045986258172271314942165029, 395862807014737096203429877321746072870515662197118533668,
  1403686187292768289225181887188735343529984
]

private theorem localCoverage19 :
    indexedCliqueCoverage localPlan19 localIndex19 4433615274775 35183551865623 localTags19 = true := by decide +kernel

theorem localCovered19 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615274775 x) (upper : packedSubset x 35183551865623)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan19 localIndex19 localIndexSound19
    localCoverage19 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows19 kept (equal rfl ▸ correct) noClique absent

private def localKeys20 : List Nat := [4433615274807, 4433615536951, 4433615799095, 4433632052023]

private def localRows20 : List SemanticReceipt := [(ofOriginal (liftPart0_1[1]'(by decide))), (ofCompact SevenBitmap.row1030 SevenBitmap.bank1030 SevenBitmap.checked1030), (ofCompact SevenBitmap.row1270 SevenBitmap.bank1270 SevenBitmap.checked1270), (ofCompact SevenBitmap.row224 SevenBitmap.bank224 SevenBitmap.checked224)]

private theorem alignedRows20 :
    localRows20.map SemanticReceipt.core = localKeys20.map (fun c => c % 2^36) := by rfl

private def localPlan20 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[10]'(by decide), batch0[47]'(by decide), batch0[58]'(by decide),
  batch0[62]'(by decide), batch1[14]'(by decide), batch1[18]'(by decide), batch1[22]'(by decide), batch1[23]'(by decide), batch1[32]'(by decide),
  batch1[36]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide), batch1[55]'(by decide), batch2[10]'(by decide), batch2[27]'(by decide),
  batch3[63]'(by decide), batch4[21]'(by decide), batch6[4]'(by decide), batch6[25]'(by decide), batch6[34]'(by decide), batch7[14]'(by decide),
  batch7[39]'(by decide), batch7[54]'(by decide), batch8[11]'(by decide), batch8[29]'(by decide), batch10[54]'(by decide), batch11[2]'(by decide),
  batch11[42]'(by decide), batch11[58]'(by decide), batch12[55]'(by decide), batch12[58]'(by decide), batch13[25]'(by decide), batch13[33]'(by decide),
  batch13[48]'(by decide), batch14[2]'(by decide), batch14[27]'(by decide), batch14[60]'(by decide), batch15[29]'(by decide), batch15[44]'(by decide),
  batch15[62]'(by decide), batch16[10]'(by decide), batch16[25]'(by decide), batch16[54]'(by decide), batch17[15]'(by decide), batch17[27]'(by decide),
  batch17[39]'(by decide), batch21[19]'(by decide), batch25[30]'(by decide), batch25[52]'(by decide), batch25[62]'(by decide), batch34[35]'(by decide),
  batch34[42]'(by decide), batch37[53]'(by decide), batch38[42]'(by decide), batch51[6]'(by decide), batch51[17]'(by decide), batch51[39]'(by decide),
  batch53[51]'(by decide), batch55[43]'(by decide)
]
  ears := group54_sharedEarTable
  accepted := localKeys20.contains
  exactCore := true

private def localIndex20 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615282967, 3, [0, 4, 8, 9], 16⟩, ⟨4433648829207, 3, [0, 3, 8, 9], 19⟩, ⟨4433682383639, 3, [0, 3, 8, 9], 19⟩,
  ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩, ⟨4435796312599, 3, [0, 3, 4, 9], 26⟩, ⟨4437910242071, 3, [0, 3, 8, 9], 19⟩, ⟨4437910250007, 3, [0, 7], 25⟩, ⟨4442205209367, 3, [0, 3, 8, 9], 19⟩,
  ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩,
  ⟨4433615545111, 3, [0, 4, 5, 8], 37⟩, ⟨4433615807255, 2, [1, 3, 4, 5, 8], 29⟩, ⟨4433632060183, 3, [1, 3, 4, 8], 29⟩, ⟨4433632314135, 3, [4, 7, 8], 30⟩, ⟨4433632576279, 3, [5, 6, 7, 8], 31⟩, ⟨4433649091351, 3, [0, 5, 8, 9], 23⟩,
  ⟨4433665606423, 3, [0, 3, 6, 8], 31⟩, ⟨4433682391831, 2, [1, 3, 4, 8, 9], 21⟩, ⟨4433682907927, 3, [3, 5, 6, 8], 25⟩, ⟨4433699160855, 3, [3, 4, 8, 9], 27⟩, ⟨4435762758455, 3, [1, 7, 8, 9], 21⟩, ⟨4435762766615, 3, [0, 4, 8], 26⟩,
  ⟨4435779535639, 3, [0, 7, 8], 26⟩, ⟨4435829867287, 3, [0, 6, 7, 8], 31⟩, ⟨4437910504215, 2, [0, 3, 5, 7, 8], 24⟩, ⟨4437910766135, 3, [3, 5, 7, 9], 31⟩, ⟨4437927019287, 3, [2, 5, 6, 8], 43⟩, ⟨4437943796503, 3, [0, 3, 5, 8], 27⟩,
  ⟨4437977874967, 3, [5, 6, 7, 8], 27⟩, ⟨4440057725719, 3, [0, 3, 7, 8], 26⟩, ⟨4442205217559, 2, [1, 3, 4, 8, 9], 21⟩, ⟨4442221986583, 2, [1, 3, 4, 6, 8], 23⟩, ⟨4443278951191, 3, [0, 3, 8, 9], 26⟩, ⟨4446500176663, 3, [0, 3, 7, 8], 35⟩,
  ⟨4450795143991, 3, [0, 3, 7, 8], 17⟩, ⟨4450795152151, 2, [1, 3, 4, 7, 8], 22⟩, ⟨4450795406103, 3, [0, 5, 7, 8], 29⟩, ⟨4450862252599, 3, [0, 6, 7, 8], 27⟩, ⟨4451868885783, 3, [0, 3, 7, 8], 26⟩, ⟨4455090111255, 3, [0, 3, 7, 8], 27⟩,
  ⟨4459385078551, 3, [0, 3, 7, 8], 37⟩, ⟨4433616061239, 3, [5, 7, 8, 9], 25⟩, ⟨4433648837399, 2, [1, 3, 4, 6, 8], 28⟩, ⟨4433649353527, 3, [3, 5, 8, 9], 25⟩, ⟨4433649615639, 3, [0, 3, 5, 8], 33⟩, ⟨4435763020599, 3, [0, 7, 8], 23⟩,
  ⟨4435796574775, 3, [0, 4, 5], 28⟩, ⟨4442205471287, 3, [0, 4, 7], 28⟩, ⟨4442272326423, 2, [1, 3, 4, 6, 8], 24⟩, ⟨4435763544599, 3, [0, 4, 5, 7], 41⟩, ⟨4435796836887, 3, [0, 5, 7, 8], 37⟩, ⟨4437910250007, 3, [0, 6, 7], 33⟩,
  ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708560290327, 2, [5, 6, 7, 8, 9], 22⟩
]

private theorem localIndexSound20 : checkSeedIndex localPlan20 localIndex20 = true :=
  index_of_summary_map localPlan20 (by decide +kernel)

private def localTags20 : Array Nat :=
  #[
  3543948553069548463693038366298161444731910337900707853, 392516430122937552921907904460736305190111619413023588390, 392420628758383520178542970505762872664578974984042385409, 3166828607166246287322136798724463687234904378744770575,
  3160818913347883056692788290487349781224154333463183394, 2975250589065828715194325069859708979235174997989523490, 3262605193965452348260778401497884776775991044553637920, 3256601346242825428843863735582510680265188778514382884,
  395294114896717625033214820541024446340246558419263488036, 392324866786266163317915223369508343679191191947078205466, 393665778462311465538749532291632825617844721158027612174, 392324856465189992183401389230128894452239795067090374691,
  398071708897497429654210030544309195048606685705330167822, 393857346160138536379210666139814959188429122748598390785, 3160818821779622307883596924284032364195797054575677500, 102683212395297045510690178397052266946895518952583331874,
  3065036480296815051490365989874029251083323248273785905, 2394559450522721867573917813692602261200529753544720417, 4118641688536249953008549040915959535464155373025296410, 3543948643656563152723742110090962764344289462135488556,
  393474216519703229431454739865227092070197784583176912934, 395772997739078510069282629324937975124932783646791827489, 395677196397695291550651931009920283694835340793452564511, 3448164658739854662753715032651046163324477100896817210,
  393852922217698091091370433797523751702478438300454879269, 396539284970100264582664550499641250647421681923879145474, 393665778462488489592242741473839018992013839145749188663, 3256601254607680139049144342970455542888010717847359543,
  1819864853621294470460759040776285490791827767592812580, 3831295851576018959288342646390428755272122105245270040, 395958587986042611477577669068215397218479172214772138025, 396443426630352514638414306706832025825021866474436497408,
  325949635389359164679261286764600
]

private theorem localCoverage20 :
    indexedCliqueCoverage localPlan20 localIndex20 4433615274807 35183551865655 localTags20 = true := by decide +kernel

theorem localCovered20 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615274807 x) (upper : packedSubset x 35183551865655)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan20 localIndex20 localIndexSound20
    localCoverage20 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows20 kept (equal rfl ▸ correct) noClique absent

private def localKeys21 : List Nat := [4433615274783, 4433615536927, 4433615799071, 4433632051999, 4435762758431]

private def localRows21 : List SemanticReceipt := [(ofOriginal (liftPart0_1[0]'(by decide))), (ofCompact SevenBitmap.row1029 SevenBitmap.bank1029 SevenBitmap.checked1029), (ofCompact SevenBitmap.row1269 SevenBitmap.bank1269 SevenBitmap.checked1269), (ofCompact SevenBitmap.row223 SevenBitmap.bank223 SevenBitmap.checked223), (ofCompact SevenBitmap.row806 SevenBitmap.bank806 SevenBitmap.checked806)]

private theorem alignedRows21 :
    localRows21.map SemanticReceipt.core = localKeys21.map (fun c => c % 2^36) := by rfl

private def localPlan21 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[10]'(by decide), batch0[47]'(by decide), batch0[58]'(by decide),
  batch0[62]'(by decide), batch1[14]'(by decide), batch1[18]'(by decide), batch1[22]'(by decide), batch1[23]'(by decide), batch1[32]'(by decide),
  batch1[36]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide), batch1[54]'(by decide), batch2[13]'(by decide), batch2[29]'(by decide),
  batch3[63]'(by decide), batch4[21]'(by decide), batch6[4]'(by decide), batch6[25]'(by decide), batch6[34]'(by decide), batch7[14]'(by decide),
  batch7[39]'(by decide), batch7[54]'(by decide), batch8[11]'(by decide), batch8[29]'(by decide), batch11[2]'(by decide), batch11[42]'(by decide),
  batch11[58]'(by decide), batch12[55]'(by decide), batch13[25]'(by decide), batch13[33]'(by decide), batch13[48]'(by decide), batch14[2]'(by decide),
  batch14[27]'(by decide), batch14[60]'(by decide), batch15[29]'(by decide), batch15[44]'(by decide), batch15[61]'(by decide), batch16[10]'(by decide),
  batch16[25]'(by decide), batch16[53]'(by decide), batch16[56]'(by decide), batch17[15]'(by decide), batch17[27]'(by decide), batch17[39]'(by decide),
  batch21[18]'(by decide), batch25[30]'(by decide), batch25[62]'(by decide), batch34[34]'(by decide), batch34[41]'(by decide), batch37[52]'(by decide),
  batch38[42]'(by decide), batch51[6]'(by decide), batch51[17]'(by decide), batch51[39]'(by decide), batch53[51]'(by decide), batch55[43]'(by decide)
]
  ears := group54_sharedEarTable
  accepted := localKeys21.contains
  exactCore := true

private def localIndex21 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615282967, 3, [0, 4, 8, 9], 16⟩, ⟨4433648829207, 3, [0, 3, 8, 9], 19⟩, ⟨4433682383639, 3, [0, 3, 8, 9], 19⟩,
  ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩, ⟨4435796312599, 3, [0, 3, 4, 9], 26⟩, ⟨4437910242071, 3, [0, 3, 8, 9], 19⟩, ⟨4437910250007, 3, [0, 7], 25⟩, ⟨4442205209367, 3, [0, 3, 8, 9], 19⟩,
  ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨5533126902551, 3, [0, 3, 8, 9], 21⟩, ⟨22025801319191, 3, [0, 3, 8, 9], 21⟩,
  ⟨4433615545111, 3, [0, 4, 5, 8], 37⟩, ⟨4433615807255, 2, [1, 3, 4, 5, 8], 29⟩, ⟨4433632060183, 3, [1, 3, 4, 8], 29⟩, ⟨4433632314135, 3, [4, 7, 8], 30⟩, ⟨4433632576279, 3, [5, 6, 7, 8], 31⟩, ⟨4433649091351, 3, [0, 5, 8, 9], 23⟩,
  ⟨4433665606423, 3, [0, 3, 6, 8], 31⟩, ⟨4433682391831, 2, [1, 3, 4, 8, 9], 21⟩, ⟨4433682907927, 3, [3, 5, 6, 8], 25⟩, ⟨4433699160855, 3, [3, 4, 8, 9], 27⟩, ⟨4435762766615, 3, [0, 4, 8], 26⟩, ⟨4435779535639, 3, [0, 7, 8], 26⟩,
  ⟨4435829867287, 3, [0, 6, 7, 8], 31⟩, ⟨4437910504215, 2, [0, 3, 5, 7, 8], 24⟩, ⟨4437927019287, 3, [2, 5, 6, 8], 43⟩, ⟨4437943796503, 3, [0, 3, 5, 8], 27⟩, ⟨4437977874967, 3, [5, 6, 7, 8], 27⟩, ⟨4440057725719, 3, [0, 3, 7, 8], 26⟩,
  ⟨4442205217559, 2, [1, 3, 4, 8, 9], 21⟩, ⟨4442221986583, 2, [1, 3, 4, 6, 8], 23⟩, ⟨4443278951191, 3, [0, 3, 8, 9], 26⟩, ⟨4446500176663, 3, [0, 3, 7, 8], 35⟩, ⟨4450795143967, 3, [1, 3, 7, 8], 17⟩, ⟨4450795152151, 2, [1, 3, 4, 7, 8], 22⟩,
  ⟨4450795406103, 3, [0, 5, 7, 8], 29⟩, ⟨4450862252575, 3, [2, 6, 7, 8], 23⟩, ⟨4450862252823, 2, [0, 3, 6, 7, 8], 22⟩, ⟨4451868885783, 3, [0, 3, 7, 8], 26⟩, ⟨4455090111255, 3, [0, 3, 7, 8], 27⟩, ⟨4459385078551, 3, [0, 3, 7, 8], 37⟩,
  ⟨4433616061215, 3, [5, 7, 8, 9], 25⟩, ⟨4433648837399, 2, [1, 3, 4, 6, 8], 28⟩, ⟨4433649615639, 3, [0, 3, 5, 8], 33⟩, ⟨4435763020575, 3, [1, 7, 8], 23⟩, ⟨4435796574751, 3, [1, 4, 5], 28⟩, ⟨4442205471263, 3, [1, 4, 7], 28⟩,
  ⟨4442272326423, 2, [1, 3, 4, 6, 8], 24⟩, ⟨4435763544599, 3, [0, 4, 5, 7], 41⟩, ⟨4435796836887, 3, [0, 5, 7, 8], 37⟩, ⟨4437910250007, 3, [0, 6, 7], 33⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708560290327, 2, [5, 6, 7, 8, 9], 22⟩
]

private theorem localIndexSound21 : checkSeedIndex localPlan21 localIndex21 = true :=
  index_of_summary_map localPlan21 (by decide +kernel)

private def localTags21 : Array Nat :=
  #[
  3160818821779622307883271846162057882137265992555626500, 103257898223121753832574558532233632890752546123402182690, 396150155774767505115414189804861212366264628259643720759, 393761560895026636714990999859161829204232782937965334544,
  396730769544043243255201097381349616945754277270764064768, 4214425582865943753947872057650424778259874019039776807, 3448164750352698867041575317591014550169825586204180527, 392797818856075496404972097054267005411939377894748327974,
  392420710602228507694490159378619062913302775092019662849, 392420710602228507694490159378619062912147039026623287311, 3543948553069548463693038366298237095986517949856878607, 392702039346295316767718900790710249633812368450287566886,
  392324856465189992162232072954660242539122072262868537402, 3448164658739854662754040110740379279319059483483836430, 3543948553070935816004792721323912483256456206107410469, 395198322232709085231189633500192291199303736636998090790,
  3927078284404075429324747538668223777602414632341471257, 393569997491007347484800983336636163500746175350269804587, 395868759801492963722348588189461708160683858245808295973, 3543948553069548463693038366298161444731927951830814752,
  392516430123071359434793289725216300279995154172668739622, 393852931055036012735251323789718364858562114372523462657, 393180944202815907035955884231765930908481088100686172218, 395198323694476948575751177184917879880002894891908665402,
  392420710602206206949291628755477527193874373021125247002, 2490341791983227038916876750644493826337392713017593871, 4214425582865943753947872057650424778259874019039772703, 395294132434670370768454247115747714286494123967420366895,
  3160818821779622329052591216552285786990865690778468384, 2394559450455811125012613630483092596247666971298234402, 397592843592264174711953178426511136067854387347242024986, 3256601254607680139049144342970379946981252709485776902,
  393761560894827316323977755384814131032459200351799935012, 3160818821781016806213003202027249969012435580160118784, 394048930116170567099885065537492687442407378649727893538, 63
]

private theorem localCoverage21 :
    indexedCliqueCoverage localPlan21 localIndex21 4433615274767 35183551865663 localTags21 = true := by decide +kernel

theorem localCovered21 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615274767 x) (upper : packedSubset x 35183551865663)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan21 localIndex21 localIndexSound21
    localCoverage21 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows21 kept (equal rfl ▸ correct) noClique absent

private def localKeys22 : List Nat := []

private def localRows22 : List SemanticReceipt := []

private theorem alignedRows22 :
    localRows22.map SemanticReceipt.core = localKeys22.map (fun c => c % 2^36) := by rfl

private def localPlan22 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group54_sharedEarTable
  accepted := localKeys22.contains
  exactCore := true

private def localIndex22 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound22 : checkSeedIndex localPlan22 localIndex22 = true :=
  index_of_summary_map localPlan22 (by decide +kernel)

private def localTags22 : Array Nat :=
  #[
  46
]

private theorem localCoverage22 :
    indexedCliqueCoverage localPlan22 localIndex22 4433615274631 35183551865511 localTags22 = true := by decide +kernel

theorem localCovered22 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615274631 x) (upper : packedSubset x 35183551865511)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan22 localIndex22 localIndexSound22
    localCoverage22 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows22 kept (equal rfl ▸ correct) noClique absent

private def localKeys23 : List Nat := [4433615274647, 4433615282839, 4433615798935, 4433648829079, 4433682383511, 4433715937943, 4437910241943, 4437977350807, 4442205209239, 4442205217431, 4450795143831, 4450795668119]

private def localRows23 : List SemanticReceipt := [(ofOriginal (liftPart0_0[3]'(by decide))), (ofCompact SevenBitmap.row255 SevenBitmap.bank255 SevenBitmap.checked255), (ofCompact SevenBitmap.row1266 SevenBitmap.bank1266 SevenBitmap.checked1266), (ofCompact SevenBitmap.row309 SevenBitmap.bank309 SevenBitmap.checked309), (ofCompact SevenBitmap.row324 SevenBitmap.bank324 SevenBitmap.checked324), (ofCompact SevenBitmap.row417 SevenBitmap.bank417 SevenBitmap.checked417), (ofCompact SevenBitmap.row811 SevenBitmap.bank811 SevenBitmap.checked811), (ofCompact SevenBitmap.row859 SevenBitmap.bank859 SevenBitmap.checked859), (ofCompact SevenBitmap.row1008 SevenBitmap.bank1008 SevenBitmap.checked1008), (ofCompact SevenBitmap.row1042 SevenBitmap.bank1042 SevenBitmap.checked1042), (ofCompact SevenBitmap.row1121 SevenBitmap.bank1121 SevenBitmap.checked1121), (ofCompact SevenBitmap.row1152 SevenBitmap.bank1152 SevenBitmap.checked1152)]

private theorem alignedRows23 :
    localRows23.map SemanticReceipt.core = localKeys23.map (fun c => c % 2^36) := by rfl

private def localPlan23 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[22]'(by decide), batch0[42]'(by decide), batch0[51]'(by decide),
  batch0[62]'(by decide), batch0[63]'(by decide), batch1[5]'(by decide), batch1[14]'(by decide), batch1[23]'(by decide), batch1[35]'(by decide),
  batch1[36]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide), batch1[56]'(by decide), batch1[59]'(by decide), batch1[61]'(by decide),
  batch1[63]'(by decide), batch2[0]'(by decide), batch2[3]'(by decide), batch2[4]'(by decide), batch2[5]'(by decide), batch2[12]'(by decide),
  batch2[28]'(by decide), batch3[62]'(by decide), batch4[20]'(by decide), batch6[3]'(by decide), batch6[24]'(by decide), batch6[33]'(by decide),
  batch7[13]'(by decide), batch7[18]'(by decide), batch7[53]'(by decide), batch8[28]'(by decide), batch11[1]'(by decide), batch11[19]'(by decide),
  batch11[41]'(by decide), batch11[49]'(by decide), batch11[57]'(by decide), batch12[54]'(by decide), batch12[59]'(by decide), batch13[24]'(by decide),
  batch13[32]'(by decide), batch13[41]'(by decide), batch13[48]'(by decide), batch13[50]'(by decide), batch14[59]'(by decide), batch15[1]'(by decide),
  batch15[6]'(by decide), batch15[7]'(by decide), batch15[28]'(by decide), batch15[43]'(by decide), batch15[54]'(by decide), batch15[55]'(by decide),
  batch16[9]'(by decide), batch16[55]'(by decide), batch17[14]'(by decide), batch17[26]'(by decide), batch17[32]'(by decide), batch17[38]'(by decide),
  batch17[46]'(by decide), batch53[51]'(by decide)
]
  ears := group54_sharedEarTable
  accepted := localKeys23.contains
  exactCore := true

private def localIndex23 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615536791, 3, [3, 4, 5, 7, 9], 33⟩, ⟨4433632051863, 2, [3, 4, 5, 8, 9], 20⟩, ⟨4433648837143, 3, [4, 5, 6, 8], 27⟩,
  ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4433682907671, 3, [5, 6, 7, 8], 17⟩, ⟨4435762758295, 2, [2, 3, 4, 5, 9], 20⟩, ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩, ⟨4437910250007, 3, [0, 7], 25⟩, ⟨4442205471255, 3, [0, 4, 7], 23⟩,
  ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054228119, 3, [3, 4, 7, 9], 14⟩, ⟨4571054236183, 2, [3, 4, 7, 8, 9], 19⟩, ⟨4571054752279, 3, [3, 5, 7, 9], 21⟩,
  ⟨4571087782423, 2, [0, 3, 5, 8, 9], 19⟩, ⟨4571121336855, 2, [0, 3, 4, 8, 9], 19⟩, ⟨4575349195287, 2, [2, 3, 7, 8, 9], 19⟩, ⟨4579644162583, 2, [0, 3, 7, 8, 9], 19⟩, ⟨4588234097175, 2, [0, 3, 7, 8, 9], 19⟩, ⟨5533126902423, 3, [5, 8, 9], 19⟩,
  ⟨22025801319063, 2, [3, 4, 5, 7, 9], 13⟩, ⟨4433615544983, 2, [3, 4, 5, 6, 7], 30⟩, ⟨4433615807127, 2, [3, 4, 5, 6, 7], 29⟩, ⟨4433632060055, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433632313991, 3, [0, 3, 5], 30⟩, ⟨4433632576151, 3, [3, 4, 5, 8], 31⟩,
  ⟨4433649091223, 3, [3, 5, 6, 7], 31⟩, ⟨4433649353367, 3, [5, 7, 8, 9], 17⟩, ⟨4433682391703, 3, [0, 3, 4, 9], 19⟩, ⟨4433699160727, 2, [3, 4, 5, 6, 8], 26⟩, ⟨4435762766471, 3, [0, 7], 25⟩, ⟨4435763020439, 2, [2, 3, 4, 5, 7], 25⟩,
  ⟨4435779535495, 3, [0, 5], 25⟩, ⟨4435796312727, 3, [0, 5, 6], 26⟩, ⟨4435829867159, 2, [2, 3, 4, 5, 6], 25⟩, ⟨4437910504087, 3, [3, 5, 7], 31⟩, ⟨4437910766231, 3, [3, 5, 7, 9], 27⟩, ⟨4437927019159, 3, [3, 4, 5, 8], 43⟩,
  ⟨4437943796375, 3, [2, 5, 8, 9], 23⟩, ⟨4437944320535, 3, [3, 5, 6, 7], 27⟩, ⟨4437977874967, 3, [5, 6, 7, 8], 27⟩, ⟨4438010905111, 3, [3, 4, 5, 6], 27⟩, ⟨4442221986455, 3, [3, 4, 8], 23⟩, ⟨4442238763671, 3, [3, 4, 7, 9], 19⟩,
  ⟨4442255540759, 3, [4, 6, 7, 8], 31⟩, ⟨4442272318103, 3, [3, 4, 7, 9], 19⟩, ⟨4444352692887, 3, [0, 6, 7], 26⟩, ⟨4446500176535, 3, [0, 7, 8, 9], 26⟩, ⟨4446533730839, 3, [0, 3, 6, 7], 35⟩, ⟨4446567285271, 3, [0, 6, 7, 8], 26⟩,
  ⟨4450795152023, 2, [3, 4, 5, 6, 7], 22⟩, ⟨4450862252695, 2, [3, 4, 5, 6, 7], 22⟩, ⟨4452942627479, 3, [2, 3, 5, 7], 24⟩, ⟨4455090111127, 2, [0, 3, 5, 7, 9], 21⟩, ⟨4455090635287, 3, [0, 3, 5, 7], 35⟩, ⟨4459385078423, 2, [3, 4, 5, 7, 9], 21⟩,
  ⟨4463680045591, 3, [0, 5, 6, 7], 23⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound23 : checkSeedIndex localPlan23 localIndex23 = true :=
  index_of_summary_map localPlan23 (by decide +kernel)

private def localTags23 : Array Nat :=
  #[
  3543948553069548463693038366298161444731910337900707853, 392516440353449014238264677964539877997492470478855929894, 392420628758538582434836845166454852349228046183406374913, 102683222625808506827010605822846095960876656544111136768,
  3831295851576018959288342651302369734907140363985028145, 392324875555275986643957844311049931902547779153654644777, 4118641688536249953008549040915959535464172828042657828, 397778426531406473666820349449208780047875268236995919916,
  392324856465189992162232072954692883278011587940206120960, 3160818821781024292663917869820980998020988739729363000, 102683222625808506827010605822846095960876656544111132706, 397012181593456690765457877645416739274840200356665164849,
  3927078284404075429324747538668223778761827520722702337, 397592798285869508718785767330061751915090140254364762155, 3831295851576018959288342646390428755272122105514561589, 392324871170771074651249089699995433753698720185857015849,
  3256601345551502327704991308754716911921956441093705742, 3543948553069548463693038371263295842965132528591700004, 392516440353449014238264677964539877997492470478855929894, 392420714987670050985537200161618061229594902468744056833,
  3448164658739854662753715032651121962156115793335554066, 3256601254607680139049469500315681719652531569076211716, 2969248110027757084724563525858268037346059583960121380, 4501769958324537076477600872235381652551101162167795744,
  3735513418747962510338178631668147925958465494044381208, 393953122837435554813217723609909232827449404444889382952, 3065036479828491916207803253649913873780869383079071744, 393953122837435554828950301322872419385230443104805453857,
  3543948553069548463693038366298236708606299639404498944, 396443444168128235979654888180786374480212419072852688934, 3448164658739854662753715032651046163324477130961588233, 2304770636065456480028359244553589398858198095470006275,
  392324849157683187755803794127039299940183283461116264473, 2969248110027757063383897413375663918638168445286813708, 4501769958324537076477600872235381652551101162167795744, 3543948553070949427299469638090612499492775408266383384,
  392516440353449014238264677964539877997492470478855929894, 3543948553069548463693038371259668290754296544333139969, 395383906542810622269846008088271647737930028556075663398, 6022940172515364761897954929802059540679014582652989
]

private theorem localCoverage23 :
    indexedCliqueCoverage localPlan23 localIndex23 4433615274647 35183551865495 localTags23 = true := by decide +kernel

theorem localCovered23 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615274647 x) (upper : packedSubset x 35183551865495)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan23 localIndex23 localIndexSound23
    localCoverage23 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows23 kept (equal rfl ▸ correct) noClique absent

private def localKeys24 : List Nat := [4433615274679, 4433615798967]

private def localRows24 : List SemanticReceipt := [(ofCompact SevenBitmap.row0 SevenBitmap.bank0 SevenBitmap.checked0), (ofCompact SevenBitmap.row1267 SevenBitmap.bank1267 SevenBitmap.checked1267)]

private theorem alignedRows24 :
    localRows24.map SemanticReceipt.core = localKeys24.map (fun c => c % 2^36) := by rfl

private def localPlan24 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch1[14]'(by decide), batch1[23]'(by decide), batch1[36]'(by decide),
  batch1[48]'(by decide), batch1[55]'(by decide), batch2[10]'(by decide), batch2[27]'(by decide), batch2[54]'(by decide), batch3[55]'(by decide),
  batch4[20]'(by decide), batch5[59]'(by decide), batch6[60]'(by decide), batch7[49]'(by decide), batch10[52]'(by decide), batch12[32]'(by decide),
  batch12[58]'(by decide), batch13[41]'(by decide), batch13[48]'(by decide), batch13[50]'(by decide), batch14[15]'(by decide), batch15[55]'(by decide),
  batch15[59]'(by decide), batch25[29]'(by decide), batch25[51]'(by decide), batch26[60]'(by decide), batch27[12]'(by decide), batch36[2]'(by decide),
  batch40[8]'(by decide), batch51[38]'(by decide), batch52[10]'(by decide), batch53[51]'(by decide), batch55[43]'(by decide)
]
  ears := group54_sharedEarTable
  accepted := localKeys24.contains
  exactCore := true

private def localIndex24 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩, ⟨4437910250007, 3, [0, 7], 25⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩,
  ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨4433615282871, 2, [0, 3, 4, 8, 9], 21⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩,
  ⟨4433615807127, 2, [3, 4, 5, 6, 7], 29⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433648829111, 3, [3, 5, 8, 9], 19⟩, ⟨4433682383543, 3, [0, 3, 8, 9], 19⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4437910241975, 3, [3, 7, 8, 9], 19⟩,
  ⟨4437910766135, 3, [3, 5, 7, 9], 31⟩, ⟨4437944320535, 3, [3, 5, 6, 7], 27⟩, ⟨4437977874967, 3, [5, 6, 7, 8], 27⟩, ⟨4438010905111, 3, [3, 4, 5, 6], 27⟩, ⟨4442205209271, 3, [3, 7, 8, 9], 19⟩, ⟨4446567285271, 3, [0, 6, 7, 8], 26⟩,
  ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4433648837287, 3, [1, 3, 4, 8], 29⟩, ⟨4433649353399, 3, [3, 5, 8, 9], 25⟩, ⟨4433682391735, 3, [3, 4, 6, 8], 23⟩, ⟨4433682907831, 3, [3, 5, 6, 8], 25⟩, ⟨4437943796407, 3, [1, 3, 5, 8], 31⟩,
  ⟨4446500176567, 3, [1, 3, 7, 8], 33⟩, ⟨4437910250151, 3, [0, 3, 8], 26⟩, ⟨4442272326311, 2, [1, 3, 4, 6, 8], 25⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708560290327, 2, [5, 6, 7, 8, 9], 22⟩
]

private theorem localIndexSound24 : checkSeedIndex localPlan24 localIndex24 = true :=
  index_of_summary_map localPlan24 (by decide +kernel)

private def localTags24 : Array Nat :=
  #[
  3543948553069548463693038366298161444731910337900707853, 392516418430924454274643020456389364838819218194929483814, 392324855094253070795774482316922024290820374156276076545, 395198309078882141202187813901038213909500300436808208408,
  392324855094253068413797913870352780046047716449068191760, 394623588175174240113495063054798830422362636345439031320, 394623588175174240113495063054798830422362636345439027233, 392420646205548536712556717919144689114771680075575201815,
  392995313125085694309987986868300629842139206838078410759, 3735513418747962489246745536482261420726635157109739520, 3831295851576018959288342651309622883998147362989084686, 2394559450277408566087074671352725773162455502326075406,
  4118641688536249953008549040915959535464155373025296410, 392803784796279189861002895487608929589802524803372875820, 394240505121215895872709348963098249169660240100679876641, 394144690626139535414255104150380489060341014779462815760,
  3160818821779622307883271846162057883289642173770764304, 393857346251126957335900470345916134451967625162242916386, 393474235519447527289262911221058913437887295939823009823, 4107
]

private theorem localCoverage24 :
    indexedCliqueCoverage localPlan24 localIndex24 4433615274679 35183551865527 localTags24 = true := by decide +kernel

theorem localCovered24 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615274679 x) (upper : packedSubset x 35183551865527)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan24 localIndex24 localIndexSound24
    localCoverage24 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows24 kept (equal rfl ▸ correct) noClique absent

private def localKeys25 : List Nat := []

private def localRows25 : List SemanticReceipt := []

private theorem alignedRows25 :
    localRows25.map SemanticReceipt.core = localKeys25.map (fun c => c % 2^36) := by rfl

private def localPlan25 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[0]'(by decide), batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide),
  batch0[26]'(by decide), batch0[41]'(by decide), batch0[46]'(by decide), batch0[57]'(by decide), batch1[4]'(by decide), batch1[21]'(by decide),
  batch1[31]'(by decide), batch1[36]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide), batch1[54]'(by decide), batch2[6]'(by decide),
  batch2[7]'(by decide), batch2[11]'(by decide), batch8[10]'(by decide), batch8[35]'(by decide), batch13[31]'(by decide), batch13[45]'(by decide),
  batch14[41]'(by decide), batch15[42]'(by decide), batch38[36]'(by decide)
]
  ears := group54_sharedEarTable
  accepted := localKeys25.contains
  exactCore := true

private def localIndex25 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615274639, 3, [3, 4, 5, 9], 15⟩, ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433615798927, 3, [3, 4, 5, 9], 19⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829071, 3, [3, 5, 8, 9], 27⟩, ⟨4433682383503, 3, [3, 4, 5, 6], 23⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4437910241935, 3, [3, 7, 8, 9], 27⟩,
  ⟨4442205209231, 3, [3, 7, 8, 9], 31⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩,
  ⟨4983371088519, 3, [3, 5, 9], 19⟩, ⟨5533126902415, 2, [1, 3, 5, 8, 9], 16⟩, ⟨4433682907791, 3, [3, 5, 6, 8], 33⟩, ⟨4433715937935, 3, [3, 5, 6, 8], 27⟩, ⟨4437943796367, 3, [1, 3, 5, 8], 39⟩, ⟨4437977350799, 3, [3, 6, 7, 8], 31⟩,
  ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4446500176527, 3, [3, 7, 8], 26⟩, ⟨4442272318095, 3, [3, 6, 7, 8], 31⟩
]

private theorem localIndexSound25 : checkSeedIndex localPlan25 localIndex25 = true :=
  index_of_summary_map localPlan25 (by decide +kernel)

private def localTags25 : Array Nat :=
  #[
  3256601254607680139049144342970379946981235082668605444, 393665800384858331691791631430330854534993767991890739236, 394719389607679690142942834734891504576319580493649805346, 3448164658739854662753715037584747973738849809073115146,
  392995342354605526531877245189567575537292913044892880904, 393761582817439692612254560422472034143047057279387500568, 2496320886214585161102758972025137674367972058030673934, 394240478905308660212308403228169397415890900057168281631,
  3160818821779622307883271846162057882137283580712521735, 393953147683341467664243145727211381779001471127293001762, 393372501760830026829772073242600980693977353655933669392, 2496306271488122220192924296227921661702909515459858447,
  393761571034751762988112340756504747025847426897296752671, 3256601254607680139049144342970455284637815621585080334, 3448164658741245758249390367038072359965373965078429732, 3448164658739854662753715037596836992131562782390685707,
  1245160025896172185197365745568129862292302621991440392, 3639730985919905678927973802494165374348972149657763858, 3262559887436996175756403774679089341968449199300673575, 393282691114613625851279625474497821266491576439393746980,
  3256601254607680139049467678052227579206183551959564319, 394336259876612774863064630289305656477161247157497888804, 392893599827379614458619493743463899734760076632135307271, 393570017951718063066394645740547272614341423495264604162,
  393570017951718062045547544977731807015693858771303665674, 4996330909910325603800233676822
]

private theorem localCoverage25 :
    indexedCliqueCoverage localPlan25 localIndex25 4433615274639 35183551865535 localTags25 = true := by decide +kernel

theorem localCovered25 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615274639 x) (upper : packedSubset x 35183551865535)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan25 localIndex25 localIndexSound25
    localCoverage25 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows25 kept (equal rfl ▸ correct) noClique absent

private def localKeys26 : List Nat := [4433615274903, 4433615799191]

private def localRows26 : List SemanticReceipt := [(ofCompact SevenBitmap.row1 SevenBitmap.bank1 SevenBitmap.checked1), (ofCompact SevenBitmap.row1271 SevenBitmap.bank1271 SevenBitmap.checked1271)]

private theorem alignedRows26 :
    localRows26.map SemanticReceipt.core = localKeys26.map (fun c => c % 2^36) := by rfl

private def localPlan26 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[47]'(by decide), batch0[58]'(by decide), batch0[62]'(by decide),
  batch1[14]'(by decide), batch1[22]'(by decide), batch1[23]'(by decide), batch1[32]'(by decide), batch1[36]'(by decide), batch1[48]'(by decide),
  batch1[61]'(by decide), batch1[63]'(by decide), batch2[0]'(by decide), batch2[3]'(by decide), batch2[4]'(by decide), batch2[12]'(by decide),
  batch2[13]'(by decide), batch2[28]'(by decide), batch2[56]'(by decide), batch3[57]'(by decide), batch3[62]'(by decide), batch4[20]'(by decide),
  batch5[61]'(by decide), batch7[13]'(by decide), batch8[11]'(by decide), batch10[55]'(by decide), batch12[54]'(by decide), batch12[59]'(by decide),
  batch13[33]'(by decide), batch13[48]'(by decide), batch15[44]'(by decide), batch15[63]'(by decide), batch16[9]'(by decide), batch16[55]'(by decide),
  batch17[27]'(by decide), batch18[5]'(by decide), batch25[30]'(by decide), batch25[53]'(by decide), batch26[61]'(by decide), batch38[42]'(by decide),
  batch51[39]'(by decide), batch53[51]'(by decide), batch55[43]'(by decide)
]
  ears := group54_sharedEarTable
  accepted := localKeys26.contains
  exactCore := true

private def localIndex26 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433648829207, 3, [0, 3, 8, 9], 19⟩, ⟨4433682383639, 3, [0, 3, 8, 9], 19⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩,
  ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩, ⟨4437910242071, 3, [0, 3, 8, 9], 19⟩, ⟨4437910250007, 3, [0, 7], 25⟩, ⟨4442205209367, 3, [0, 3, 8, 9], 19⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩,
  ⟨4571054752279, 3, [3, 5, 7, 9], 21⟩, ⟨4571087782423, 2, [0, 3, 5, 8, 9], 19⟩, ⟨4571121336855, 2, [0, 3, 4, 8, 9], 19⟩, ⟨4575349195287, 2, [2, 3, 7, 8, 9], 19⟩, ⟨4579644162583, 2, [0, 3, 7, 8, 9], 19⟩, ⟨5533126902423, 3, [5, 8, 9], 19⟩,
  ⟨5533126902551, 3, [0, 3, 8, 9], 21⟩, ⟨22025801319063, 2, [3, 4, 5, 7, 9], 13⟩, ⟨4433615283095, 2, [0, 3, 4, 8, 9], 21⟩, ⟨4433615537047, 3, [3, 5, 7, 8], 25⟩, ⟨4433615544983, 2, [3, 4, 5, 6, 7], 30⟩, ⟨4433615807127, 2, [3, 4, 5, 6, 7], 29⟩,
  ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433649091223, 3, [3, 5, 6, 7], 31⟩, ⟨4433682907927, 3, [3, 5, 6, 8], 25⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4437910504087, 3, [3, 5, 7], 31⟩, ⟨4437910766231, 3, [3, 5, 7, 9], 27⟩,
  ⟨4437943796503, 3, [0, 3, 5, 8], 27⟩, ⟨4437977874967, 3, [5, 6, 7, 8], 27⟩, ⟨4446500176663, 3, [0, 3, 7, 8], 35⟩, ⟨4450795144087, 3, [0, 3, 7, 8], 23⟩, ⟨4450795152023, 2, [3, 4, 5, 6, 7], 22⟩, ⟨4450862252695, 2, [3, 4, 5, 6, 7], 22⟩,
  ⟨4455090111255, 3, [0, 3, 7, 8], 27⟩, ⟨4571054228375, 3, [3, 7, 8, 9], 20⟩, ⟨4433648837399, 2, [1, 3, 4, 6, 8], 28⟩, ⟨4433649353623, 3, [3, 5, 8, 9], 25⟩, ⟨4433682391959, 3, [3, 4, 6, 8], 23⟩, ⟨4442272326423, 2, [1, 3, 4, 6, 8], 24⟩,
  ⟨4437910250007, 3, [0, 6, 7], 33⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708560290327, 2, [5, 6, 7, 8, 9], 22⟩
]

private theorem localIndexSound26 : checkSeedIndex localPlan26 localIndex26 = true :=
  index_of_summary_map localPlan26 (by decide +kernel)

private def localTags26 : Array Nat :=
  #[
  3160818821779622307883271846162057882137265992555692036, 102683215318300320172496014804421932379461558264448417826, 393180942741291968619562008334521391334019318820010787889, 393761560894937433734196877366595611382026084555319939073,
  392702037884771378351324700365070111087960954843965755392, 392420688679681646985747855700205036450782017141758365697, 392420688679681646985747855700205036449629095787474456590, 3543948553069548463693038366298237040644315365236543502,
  392606258374991198714071504101509728532376790417673486374, 3448164658739854662754039635390747209758818493674885163, 3543948553070934795157691800052196787902516143094890533, 394910974934224916841932711169964861704085081338277199910,
  3735513418747962489246745536482261419576510792636829720, 393474217980914962503286538638287935798222830732724207656, 2975205281712256880014599565936763391138233893659938816, 392324901771740749420222537263935803398619734102114959392,
  394330304166184612006668219597905964598866713571796586507, 394910972011443266703398501761355831278136781670820679707, 3256601254607680139049144342970379946981252722369040389, 2975235973202038658014086042104789442561018201455722532,
  394432059847482787875758833392248882017792441108729495584, 78
]

private theorem localCoverage26 :
    indexedCliqueCoverage localPlan26 localIndex26 4433615274887 35183551865783 localTags26 = true := by decide +kernel

theorem localCovered26 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615274887 x) (upper : packedSubset x 35183551865783)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan26 localIndex26 localIndexSound26
    localCoverage26 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows26 kept (equal rfl ▸ correct) noClique absent

private def localKeys27 : List Nat := []

private def localRows27 : List SemanticReceipt := []

private theorem alignedRows27 :
    localRows27.map SemanticReceipt.core = localKeys27.map (fun c => c % 2^36) := by rfl

private def localPlan27 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[0]'(by decide), batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide),
  batch0[26]'(by decide), batch0[41]'(by decide), batch0[46]'(by decide), batch0[57]'(by decide), batch1[4]'(by decide), batch1[21]'(by decide),
  batch1[31]'(by decide), batch1[36]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide), batch1[54]'(by decide), batch2[6]'(by decide),
  batch2[7]'(by decide), batch2[11]'(by decide), batch8[10]'(by decide), batch8[35]'(by decide), batch13[31]'(by decide), batch13[45]'(by decide),
  batch14[41]'(by decide), batch15[42]'(by decide), batch38[36]'(by decide), batch53[51]'(by decide), batch53[53]'(by decide)
]
  ears := group54_sharedEarTable
  accepted := localKeys27.contains
  exactCore := true

private def localIndex27 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615274639, 3, [3, 4, 5, 9], 15⟩, ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433615798927, 3, [3, 4, 5, 9], 19⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829071, 3, [3, 5, 8, 9], 27⟩, ⟨4433682383503, 3, [3, 4, 5, 6], 23⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4437910241935, 3, [3, 7, 8, 9], 27⟩,
  ⟨4442205209231, 3, [3, 7, 8, 9], 31⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩,
  ⟨4983371088519, 3, [3, 5, 9], 19⟩, ⟨5533126902415, 2, [1, 3, 5, 8, 9], 16⟩, ⟨4433682907791, 3, [3, 5, 6, 8], 33⟩, ⟨4433715937935, 3, [3, 5, 6, 8], 27⟩, ⟨4437943796367, 3, [1, 3, 5, 8], 39⟩, ⟨4437977350799, 3, [3, 6, 7, 8], 31⟩,
  ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4446500176527, 3, [3, 7, 8], 26⟩, ⟨4442272318095, 3, [3, 6, 7, 8], 31⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound27 : checkSeedIndex localPlan27 localIndex27 = true :=
  index_of_summary_map localPlan27 (by decide +kernel)

private def localTags27 : Array Nat :=
  #[
  3256601254607680139049144342970379946981235082668605444, 393857365250514444616095433828363823156656869340625567780, 393761575419256674959652100996093128014793048241352871951, 2969248201038491696184229508113615216382365748411568142,
  393665800384678538377808878200138328169673259341035143200, 3448164658739854662753715032651046164474020901738385430, 393372501760830026829823996131961868423534145748714520613, 393085158846917672647655373330067452522599164972582703119,
  1819864762099019842132273204586283770281329204722012175, 3831295851576018959288342646390428755272122105245270040, 3262559887749206608613718139961049525329073544861777961, 393282691114613630615232762367636309753736080544278249508,
  3065036388863751570654929287300941505264853562624573471, 394432046693767334961153543909414221799280844017978441761, 3256601254607680139049144342970455284634719443818057738, 3166793531439160778509413567456721937234371582670209060,
  3160818821779622329125281708745301208951429259271077922, 392707976056600072160307269518900451278901929999520235554, 3448164658739854662753715032651046163324459491512877061, 392516411191255136880318391685129988548450407253876801573,
  393372501760830026829772072133406705494276627346317447184, 394527845203068800580709410662750729539130113554104848385, 3448164749661376106132825092651006750740014530018545674, 2490341791984616752041377660679143707936238003711709192,
  393857343328190586930267356168400589457575000150569386015, 394240478905107950102630458229519428230376680060930101249, 393282686730086417536991509544083990043218173689275023386, 1440000102767788494868
]

private theorem localCoverage27 :
    indexedCliqueCoverage localPlan27 localIndex27 4433615274895 35183551865791 localTags27 = true := by decide +kernel

theorem localCovered27 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615274895 x) (upper : packedSubset x 35183551865791)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan27 localIndex27 localIndexSound27
    localCoverage27 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows27 kept (equal rfl ▸ correct) noClique absent

private def localKeys28 : List Nat := []

private def localRows28 : List SemanticReceipt := []

private theorem alignedRows28 :
    localRows28.map SemanticReceipt.core = localKeys28.map (fun c => c % 2^36) := by rfl

private def localPlan28 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[4]'(by decide), batch1[14]'(by decide), batch1[36]'(by decide),
  batch1[48]'(by decide), batch1[55]'(by decide), batch1[61]'(by decide), batch2[10]'(by decide), batch2[12]'(by decide), batch2[55]'(by decide),
  batch3[55]'(by decide), batch3[56]'(by decide), batch4[11]'(by decide), batch5[59]'(by decide), batch5[60]'(by decide), batch6[61]'(by decide),
  batch7[50]'(by decide), batch10[52]'(by decide), batch10[53]'(by decide), batch12[33]'(by decide), batch13[41]'(by decide), batch14[16]'(by decide),
  batch15[59]'(by decide), batch15[60]'(by decide), batch18[4]'(by decide), batch27[13]'(by decide), batch27[45]'(by decide), batch36[2]'(by decide),
  batch36[3]'(by decide), batch36[6]'(by decide), batch38[37]'(by decide), batch40[8]'(by decide), batch40[9]'(by decide), batch53[51]'(by decide)
]
  ears := group54_sharedEarTable
  accepted := localKeys28.contains
  exactCore := true

private def localIndex28 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615274583, 3, [3, 4, 5, 9], 15⟩, ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩,
  ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054752279, 3, [3, 5, 7, 9], 21⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533126902423, 3, [5, 8, 9], 19⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩,
  ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615798871, 3, [3, 4, 5, 9], 19⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829015, 3, [3, 5, 8, 9], 27⟩,
  ⟨4433682383447, 3, [3, 4, 5, 6], 23⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4437910241879, 3, [3, 7, 8, 9], 27⟩, ⟨4437944320535, 3, [3, 5, 6, 7], 27⟩, ⟨4442205209175, 3, [3, 7, 8, 9], 31⟩,
  ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4571054228055, 2, [3, 5, 7, 8, 9], 20⟩, ⟨4433682907735, 3, [3, 5, 6, 8], 33⟩, ⟨4433715937879, 3, [3, 5, 6, 8], 27⟩, ⟨4437943796407, 3, [1, 3, 5, 8], 31⟩,
  ⟨4437943796311, 3, [0, 3, 5, 8], 39⟩, ⟨4437977350743, 3, [3, 6, 7, 8], 31⟩, ⟨4442272318039, 3, [3, 6, 7, 8], 31⟩, ⟨4446500176567, 3, [1, 3, 7, 8], 33⟩, ⟨4446500176471, 3, [3, 7, 8], 26⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound28 : checkSeedIndex localPlan28 localIndex28 = true :=
  index_of_summary_map localPlan28 (by decide +kernel)

private def localTags28 : Array Nat :=
  #[
  2394559359065967566777140790297240270102682377401466887, 392606261298039075546849520423519337582814522846568448026, 394719369146833788182364428944646364866053547824708715569, 394042964175409339041664455654266832117045752994849751073,
  392899530691921740691872384221414650090568579475750981664, 2490341791984619814676141218301330418885653968722329634, 394719369146500658912242014030516760252488796123732901919, 2969248201417597899085241642222226430975277090065158149,
  393857379865575420452059899461074105657286459466761437216, 3256601254607680139049144342970379946981235082937438221, 392516419892426091605514784562006711699474065431514644516, 3448164658741245758176698839916228002267426566282088449,
  395389871021890406093003339434146665566210141947032506389, 3262548195401597102525462536213410534630899867114999839, 2394559450322011077367260220634305819506110812373712932, 392420676987891555790509816302141731902091404549736562714,
  394144690626540948827802693882635457852251372047548026887, 394432033540051889575150563546244358583612753897909260315, 24160437477216293242578844792692747735059
]

private theorem localCoverage28 :
    indexedCliqueCoverage localPlan28 localIndex28 4433615274567 35183551865855 localTags28 = true := by decide +kernel

theorem localCovered28 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615274567 x) (upper : packedSubset x 35183551865855)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan28 localIndex28 localIndexSound28
    localCoverage28 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows28 kept (equal rfl ▸ correct) noClique absent

private def localKeys29 : List Nat := []

private def localRows29 : List SemanticReceipt := []

private theorem alignedRows29 :
    localRows29.map SemanticReceipt.core = localKeys29.map (fun c => c % 2^36) := by rfl

private def localPlan29 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group54_sharedEarTable
  accepted := localKeys29.contains
  exactCore := true

private def localIndex29 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound29 : checkSeedIndex localPlan29 localIndex29 = true :=
  index_of_summary_map localPlan29 (by decide +kernel)

private def localTags29 : Array Nat :=
  #[
  46
]

private theorem localCoverage29 :
    indexedCliqueCoverage localPlan29 localIndex29 4433615278599 35183551869479 localTags29 = true := by decide +kernel

theorem localCovered29 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615278599 x) (upper : packedSubset x 35183551869479)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan29 localIndex29 localIndexSound29
    localCoverage29 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows29 kept (equal rfl ▸ correct) noClique absent

private def localKeys30 : List Nat := [4433615278615, 4433632055831, 4433682387479, 4433699164695, 4437910245911, 4437927023127, 4437977354775, 4437994131991, 4442205213207, 4442272322071, 4450795147799, 4450862256663, 4455090115095, 4459385082391, 22025801323031, 22030096290327, 22042981192215, 22047276159511]

private def localRows30 : List SemanticReceipt := [(ofOriginal (liftPart0_3[2]'(by decide))), (ofCompact SevenBitmap.row233 SevenBitmap.bank233 SevenBitmap.checked233), (ofCompact SevenBitmap.row334 SevenBitmap.bank334 SevenBitmap.checked334), (ofCompact SevenBitmap.row387 SevenBitmap.bank387 SevenBitmap.checked387), (ofOriginal (liftPart42_0[0]'(by decide))), (ofCompact SevenBitmap.row844 SevenBitmap.bank844 SevenBitmap.checked844), (ofCompact SevenBitmap.row869 SevenBitmap.bank869 SevenBitmap.checked869), (ofCompact SevenBitmap.row889 SevenBitmap.bank889 SevenBitmap.checked889), (ofCompact SevenBitmap.row1035 SevenBitmap.bank1035 SevenBitmap.checked1035), (ofCompact SevenBitmap.row1064 SevenBitmap.bank1064 SevenBitmap.checked1064), (ofCompact SevenBitmap.row1124 SevenBitmap.bank1124 SevenBitmap.checked1124), (ofCompact SevenBitmap.row1182 SevenBitmap.bank1182 SevenBitmap.checked1182), (ofCompact SevenBitmap.row1229 SevenBitmap.bank1229 SevenBitmap.checked1229), (ofCompact SevenBitmap.row1235 SevenBitmap.bank1235 SevenBitmap.checked1235), (ofOriginal (liftPart0_3[2]'(by decide))), (ofOriginal (liftPart42_0[0]'(by decide))), (ofCompact SevenBitmap.row1124 SevenBitmap.bank1124 SevenBitmap.checked1124), (ofCompact SevenBitmap.row1229 SevenBitmap.bank1229 SevenBitmap.checked1229)]

private theorem alignedRows30 :
    localRows30.map SemanticReceipt.core = localKeys30.map (fun c => c % 2^36) := by rfl

private def localPlan30 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[24]'(by decide), batch0[28]'(by decide), batch0[50]'(by decide),
  batch0[62]'(by decide), batch1[8]'(by decide), batch1[14]'(by decide), batch1[35]'(by decide), batch1[36]'(by decide), batch1[39]'(by decide),
  batch1[47]'(by decide), batch1[48]'(by decide), batch1[58]'(by decide), batch2[16]'(by decide), batch2[37]'(by decide), batch4[35]'(by decide),
  batch6[27]'(by decide), batch6[36]'(by decide), batch7[20]'(by decide), batch7[41]'(by decide), batch8[13]'(by decide), batch11[21]'(by decide),
  batch11[44]'(by decide), batch11[51]'(by decide), batch11[60]'(by decide), batch12[61]'(by decide), batch13[36]'(by decide), batch14[4]'(by decide),
  batch15[3]'(by decide), batch15[6]'(by decide), batch15[11]'(by decide), batch15[30]'(by decide), batch15[47]'(by decide), batch16[29]'(by decide),
  batch17[17]'(by decide), batch17[35]'(by decide), batch19[17]'(by decide), batch27[56]'(by decide), batch37[58]'(by decide), batch53[51]'(by decide)
]
  ears := group54_sharedEarTable
  accepted := localKeys30.contains
  exactCore := true

private def localIndex30 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615540759, 3, [4, 7, 8, 9], 24⟩, ⟨4433615802903, 3, [5, 7, 8, 9], 24⟩, ⟨4433648833047, 3, [4, 5, 8, 9], 15⟩,
  ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435762762263, 3, [0, 4, 9], 20⟩, ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩, ⟨4442205471255, 3, [0, 4, 7], 23⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4442221986327, 3, [4, 7, 8, 9], 31⟩,
  ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054232087, 3, [3, 7, 8, 9], 30⟩, ⟨5533126906391, 2, [3, 5, 7, 8, 9], 16⟩, ⟨22025818096151, 2, [2, 4, 7, 8, 9], 13⟩, ⟨4433616065047, 3, [4, 5, 7, 8], 33⟩,
  ⟨4433632317975, 3, [0, 4, 8], 28⟩, ⟨4433632580119, 3, [5, 6, 7, 8], 31⟩, ⟨4433649357335, 3, [5, 6, 7, 8], 29⟩, ⟨4433665610263, 3, [4, 5, 8, 9], 27⟩, ⟨4433682911767, 2, [3, 4, 5, 6, 8], 26⟩, ⟨4435763024407, 3, [4, 7, 8], 26⟩,
  ⟨4435779539479, 3, [0, 4, 8], 30⟩, ⟨4435796316695, 2, [1, 4, 5, 6, 8], 25⟩, ⟨4435829871127, 3, [0, 4, 6, 8], 28⟩, ⟨4437910770199, 3, [3, 5, 7, 8], 39⟩, ⟨4437943800343, 3, [3, 6, 7, 8], 27⟩, ⟨4438983987735, 3, [0, 7], 25⟩,
  ⟨4442238767639, 3, [4, 7, 8, 9], 19⟩, ⟨4442255540759, 3, [4, 6, 7, 8], 31⟩, ⟨4442289095191, 3, [4, 6, 7, 8], 31⟩, ⟨4444352696855, 3, [0, 4, 7], 25⟩, ⟨4446500180503, 3, [3, 4, 6, 7], 31⟩, ⟨4450795672087, 2, [3, 4, 5, 7, 8], 22⟩,
  ⟨4452942631447, 3, [0, 4, 7], 32⟩, ⟨4455157219863, 3, [0, 6, 7, 8], 28⟩, ⟨22034391257623, 3, [4, 6, 9], 17⟩, ⟨4433732719127, 3, [4, 5, 6, 8], 27⟩, ⟨4442205475351, 3, [4, 7, 8], 30⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound30 : checkSeedIndex localPlan30 localIndex30 = true :=
  index_of_summary_map localPlan30 (by decide +kernel)

private def localTags30 : Array Nat :=
  #[
  3639730985919905678927973802494165374348972149657763858, 392420628758360176473248278198074944391398414300092039207, 4501774342851750494954812324396248732581531631598178318, 3735513418747962489247067445436631373576198493666608176,
  393665779923523197930016598174827767109998636213780152360, 102683243086831429459651460674433753988838931727166738432, 3735513418747962489246745541395411195905342543762490417, 393665779923523197930016598169886887285233646776756011048,
  102677269929639658059424762214522442540137597930863595520, 392989377875613554594008301402029032143291332643615867953, 3735513418747962489246745536482261420730294348988813312, 393665779923523197930016598171128454101977870939179253800,
  102678770891821196896721757398845642162798784573585231872, 3831295851576018959288342651302369587333187774308090929, 392324865324764525327595878510387824525792814623426805801, 4501769958324537076477600872235381652551101162167796240,
  2496329655759631454883080886471351807041641803670357042, 102778975828447709761161135794305846826233797588732084255, 392420669589574734007003409183029669184765292557029740559, 3639730985919905678927973802494240914919737465017208846,
  392324865324764525327595878510387823917049134278219661351, 393569997490985046739804953398914459221526599603272683533, 3735513418747962489246745536482261419576510792905330716, 393665779923523197930016598174801170741967114371936616488,
  3639730985919905678928296741398932253688132106621554688, 392420628758360176473248600260555564875930732056250155047, 3639730985919905678927973802494240896474682236872953870, 392420628758360176473248600260555564875930732056250155047,
  3927078284404075429324747538668223778755353647796719630, 393474216519680928686157555522545175556147273864640725035, 395294072512166616027867088324964728720296149223376162848, 392702034961701200433065786573279799759915493855753408540,
  2490341791983227038901603145433890008304832183066103808, 3166771608602386277634005394644151270339491544468291615, 2969248200949288715431644682277780793425232200315699234, 394048911116716176887864934901787651506955492251974828064,
  4113
]

private theorem localCoverage30 :
    indexedCliqueCoverage localPlan30 localIndex30 4433615278615 35183551861271 localTags30 = true := by decide +kernel

theorem localCovered30 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615278615 x) (upper : packedSubset x 35183551861271)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan30 localIndex30 localIndexSound30
    localCoverage30 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows30 kept (equal rfl ▸ correct) noClique absent

private def localKeys31 : List Nat := [4433615286807]

private def localRows31 : List SemanticReceipt := [(ofOriginal (liftPart1_2[2]'(by decide)))]

private theorem alignedRows31 :
    localRows31.map SemanticReceipt.core = localKeys31.map (fun c => c % 2^36) := by rfl

private def localPlan31 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[24]'(by decide), batch0[43]'(by decide), batch0[51]'(by decide),
  batch0[59]'(by decide), batch0[62]'(by decide), batch1[23]'(by decide), batch1[47]'(by decide), batch1[58]'(by decide), batch2[16]'(by decide),
  batch2[32]'(by decide), batch4[23]'(by decide), batch8[30]'(by decide), batch10[60]'(by decide), batch11[21]'(by decide), batch11[44]'(by decide),
  batch11[60]'(by decide), batch14[29]'(by decide), batch15[30]'(by decide), batch16[13]'(by decide), batch17[17]'(by decide), batch24[53]'(by decide),
  batch25[33]'(by decide), batch37[58]'(by decide), batch41[4]'(by decide), batch41[49]'(by decide), batch53[51]'(by decide)
]
  ears := group54_sharedEarTable
  accepted := localKeys31.contains
  exactCore := true

private def localIndex31 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615540759, 3, [4, 7, 8, 9], 24⟩, ⟨4433632059927, 3, [0, 4, 8, 9], 24⟩, ⟨4433648837143, 3, [4, 5, 6, 8], 27⟩,
  ⟨4433682391575, 3, [0, 3, 4, 9], 15⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4437910250007, 3, [0, 7], 25⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4571054232087, 3, [3, 7, 8, 9], 30⟩, ⟨5533126906391, 2, [3, 5, 7, 8, 9], 16⟩,
  ⟨22025801327127, 2, [4, 5, 6, 7, 9], 13⟩, ⟨4433615811095, 2, [1, 3, 4, 5, 8], 29⟩, ⟨4433699168791, 3, [0, 4, 6, 8], 27⟩, ⟨4435762762263, 3, [0, 4, 8, 9], 27⟩, ⟨4435763024407, 3, [4, 7, 8], 26⟩, ⟨4435779539479, 3, [0, 4, 8], 30⟩,
  ⟨4435829871127, 3, [0, 4, 6, 8], 28⟩, ⟨4442205221399, 3, [0, 3, 4, 9], 19⟩, ⟨4444352696855, 3, [0, 4, 7], 25⟩, ⟨4450795155991, 2, [0, 4, 7, 8, 9], 21⟩, ⟨4452942631447, 3, [0, 4, 7], 32⟩, ⟨4433632326167, 3, [0, 4, 8], 30⟩,
  ⟨4433648841239, 3, [4, 5, 6, 8], 39⟩, ⟨4442205475351, 3, [4, 7, 8], 30⟩, ⟨4450795418135, 3, [4, 7, 8], 26⟩, ⟨4450862264855, 2, [0, 4, 6, 7, 8], 23⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound31 : checkSeedIndex localPlan31 localIndex31 = true :=
  index_of_summary_map localPlan31 (by decide +kernel)

private def localTags31 : Array Nat :=
  #[
  3639730985919905678927973802494165374348972149657763858, 392420628758270973492454477451076771945782788236050432039, 393282656038684452408342261398309643330534785262328745994, 394432026232743028059833670002281962972376237253165584384,
  3927078284404075429324747538668223777602414632608731156, 3448164749951285453442062616750697390884093353271885867, 392803776027447778642815778006359847393399290021624021029, 3448164749549872039837035868570725385488043305403547673,
  2490341791983227038870449681185659859049431180400136196, 392995335047052739407875000061549666497935551733591703583, 17648290566168
]

private theorem localCoverage31 :
    indexedCliqueCoverage localPlan31 localIndex31 4433615286807 35183551869463 localTags31 = true := by decide +kernel

theorem localCovered31 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615286807 x) (upper : packedSubset x 35183551869463)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan31 localIndex31 localIndexSound31
    localCoverage31 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows31 kept (equal rfl ▸ correct) noClique absent

private def localKeys32 : List Nat := [4433615278647, 4433632055863, 4433682387511, 4433699164727, 4437910245943, 4437927023159, 4437977354807, 4437994132023]

private def localRows32 : List SemanticReceipt := [(ofOriginal (liftPart0_3[4]'(by decide))), (ofCompact SevenBitmap.row235 SevenBitmap.bank235 SevenBitmap.checked235), (ofCompact SevenBitmap.row336 SevenBitmap.bank336 SevenBitmap.checked336), (ofCompact SevenBitmap.row389 SevenBitmap.bank389 SevenBitmap.checked389), (ofCompact SevenBitmap.row822 SevenBitmap.bank822 SevenBitmap.checked822), (ofCompact SevenBitmap.row846 SevenBitmap.bank846 SevenBitmap.checked846), (ofCompact SevenBitmap.row871 SevenBitmap.bank871 SevenBitmap.checked871), (ofCompact SevenBitmap.row891 SevenBitmap.bank891 SevenBitmap.checked891)]

private theorem alignedRows32 :
    localRows32.map SemanticReceipt.core = localKeys32.map (fun c => c % 2^36) := by rfl

private def localPlan32 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[24]'(by decide), batch0[28]'(by decide), batch0[43]'(by decide),
  batch0[62]'(by decide), batch1[14]'(by decide), batch1[23]'(by decide), batch1[36]'(by decide), batch1[39]'(by decide), batch1[47]'(by decide),
  batch1[48]'(by decide), batch1[55]'(by decide), batch2[10]'(by decide), batch2[27]'(by decide), batch2[63]'(by decide), batch4[23]'(by decide),
  batch4[35]'(by decide), batch6[27]'(by decide), batch6[36]'(by decide), batch7[1]'(by decide), batch7[20]'(by decide), batch7[45]'(by decide),
  batch8[13]'(by decide), batch10[60]'(by decide), batch11[21]'(by decide), batch11[44]'(by decide), batch11[51]'(by decide), batch11[60]'(by decide),
  batch12[61]'(by decide), batch13[36]'(by decide), batch14[4]'(by decide), batch14[23]'(by decide), batch15[6]'(by decide), batch15[11]'(by decide),
  batch15[30]'(by decide), batch15[47]'(by decide), batch16[5]'(by decide), batch16[29]'(by decide), batch16[54]'(by decide), batch17[17]'(by decide),
  batch24[53]'(by decide), batch25[33]'(by decide), batch27[1]'(by decide), batch27[50]'(by decide), batch37[53]'(by decide), batch38[25]'(by decide),
  batch40[37]'(by decide), batch47[7]'(by decide), batch51[3]'(by decide), batch51[39]'(by decide), batch53[51]'(by decide), batch55[43]'(by decide)
]
  ears := group54_sharedEarTable
  accepted := localKeys32.contains
  exactCore := true

private def localIndex32 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615540759, 3, [4, 7, 8, 9], 24⟩, ⟨4433615802903, 3, [5, 7, 8, 9], 24⟩, ⟨4433632059927, 3, [0, 4, 8, 9], 24⟩,
  ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩, ⟨4437910250007, 3, [0, 7], 25⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4442221986327, 3, [4, 7, 8, 9], 31⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩,
  ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨4433615286839, 3, [0, 4, 8, 9], 16⟩, ⟨4433615811095, 2, [1, 3, 4, 5, 8], 29⟩,
  ⟨4433616065047, 3, [4, 5, 7, 8], 33⟩, ⟨4433632317975, 3, [0, 4, 8], 28⟩, ⟨4433632580119, 3, [5, 6, 7, 8], 31⟩, ⟨4433648833079, 3, [4, 5, 8, 9], 27⟩, ⟨4433649357335, 3, [5, 6, 7, 8], 29⟩, ⟨4433665868311, 3, [0, 5, 6, 8], 30⟩,
  ⟨4433682911767, 2, [3, 4, 5, 6, 8], 26⟩, ⟨4435762762263, 3, [0, 4, 8, 9], 27⟩, ⟨4435763024407, 3, [4, 7, 8], 26⟩, ⟨4435779539479, 3, [0, 4, 8], 30⟩, ⟨4435796316695, 2, [1, 4, 5, 6, 8], 25⟩, ⟨4435829871127, 3, [0, 4, 6, 8], 28⟩,
  ⟨4437910770199, 3, [3, 5, 7, 8], 39⟩, ⟨4437943800343, 3, [3, 6, 7, 8], 27⟩, ⟨4438983987735, 3, [0, 7], 25⟩, ⟨4442205213239, 3, [4, 7, 8, 9], 19⟩, ⟨4442255540759, 3, [4, 6, 7, 8], 31⟩, ⟨4442289095191, 3, [4, 6, 7, 8], 31⟩,
  ⟨4444352696855, 3, [0, 4, 7], 25⟩, ⟨4446500180503, 3, [3, 4, 6, 7], 31⟩, ⟨4450795147831, 3, [4, 7, 8, 9], 28⟩, ⟨4450795672087, 2, [3, 4, 5, 7, 8], 22⟩, ⟨4450862252599, 3, [0, 6, 7, 8], 27⟩, ⟨4452942631447, 3, [0, 4, 7], 32⟩,
  ⟨4433632326167, 3, [0, 4, 8], 30⟩, ⟨4433648841239, 3, [4, 5, 6, 8], 39⟩, ⟨4433682395703, 3, [0, 4, 8, 9], 19⟩, ⟨4433715941943, 3, [4, 5, 6, 8], 27⟩, ⟨4442205471287, 3, [0, 4, 7], 28⟩, ⟨4442238767671, 3, [4, 6, 7, 8], 31⟩,
  ⟨4450795156023, 3, [1, 4, 7, 8], 24⟩, ⟨4433699172887, 3, [0, 4, 6, 8], 35⟩, ⟨4435763024407, 3, [0, 4, 8], 35⟩, ⟨4437910250007, 3, [0, 6, 7], 33⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708560290327, 2, [5, 6, 7, 8, 9], 22⟩
]

private theorem localIndexSound32 : checkSeedIndex localPlan32 localIndex32 = true :=
  index_of_summary_map localPlan32 (by decide +kernel)

private def localTags32 : Array Nat :=
  #[
  3543948553069548463693038366298161444731910337900707853, 392516427199934278260091683459649570102288519108500062246, 392420673974079645999712163794068451997788907087105691649, 3831295851576018959288342646390503723994929533523333133,
  392324863863262887996687768009844456557606150775845355561, 395773019752234690253418167361563202967037632783160049700, 4118641688536249953008549040915959535464155373025300512, 3262597886457265013181453308435071774407921069676494892,
  3256601346131321702840826026148091543596803008795836452, 102774549030752269796244063346005489304799525778038784036, 3160818821779622329172014519651845097604172794148687886, 2969248110029158027203215069857950417707420167511998498,
  4501769958324537076477600872235381652551101162167795744, 393276720789527295086414820142215200290629702797128372239, 4214425582865943753947872057650424778259874019306835968, 394910985164736378158253135188958582862437518928295952431,
  4214425582865943753947872057650424778259874019039772703, 3166809607890264078594839966291132367331291508247560239, 102683209472293770848884341989682601514329479640718245922, 3065036388863757355517473317117875713681140645089903665,
  394910996765851648563983031716809594076536233407155404833, 393186930604020220997202915006169658055093587300224401432, 3160818821779622307883271846162133478049952507751763998, 392606253990397082400759052040065622541082715719532281890,
  3256601254607680139049467361143204502519346064659845120, 394048935962153413714821876040371659507519629392387178532, 3639730985919905678927973802494165374348972149657763858, 3262609578470363660404798937913733505527744765819879463,
  3070989176867065662914284833840576629998666811953184804, 3256601254607680160446925092028237792395357378027061281, 3448164750241195141038537608226713110746349865806397476, 397209732860294819665194039373313419411259901743632613413,
  393378435548174722017727000189700693091177637542651170845, 2298771171554316026488502297528367515703875605948006434, 397209741630375074996210307899957447927177328684743393305, 75872623136398152962098
]

private theorem localCoverage32 :
    indexedCliqueCoverage localPlan32 localIndex32 4433615278647 35183551869495 localTags32 = true := by decide +kernel

theorem localCovered32 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615278647 x) (upper : packedSubset x 35183551869495)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan32 localIndex32 localIndexSound32
    localCoverage32 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows32 kept (equal rfl ▸ correct) noClique absent

private def localKeys33 : List Nat := [4433615278623, 4433632055839, 4433682387487, 4433699164703, 4437910245919, 4437927023135, 4437977354783, 4437994131999, 4442205213215, 4450795147807, 4455090115103, 22025801323039, 22030096290335, 22042981192223, 22047276159519]

private def localRows33 : List SemanticReceipt := [(ofOriginal (liftPart0_3[3]'(by decide))), (ofCompact SevenBitmap.row234 SevenBitmap.bank234 SevenBitmap.checked234), (ofCompact SevenBitmap.row335 SevenBitmap.bank335 SevenBitmap.checked335), (ofCompact SevenBitmap.row388 SevenBitmap.bank388 SevenBitmap.checked388), (ofCompact SevenBitmap.row821 SevenBitmap.bank821 SevenBitmap.checked821), (ofCompact SevenBitmap.row845 SevenBitmap.bank845 SevenBitmap.checked845), (ofCompact SevenBitmap.row870 SevenBitmap.bank870 SevenBitmap.checked870), (ofCompact SevenBitmap.row890 SevenBitmap.bank890 SevenBitmap.checked890), (ofCompact SevenBitmap.row1036 SevenBitmap.bank1036 SevenBitmap.checked1036), (ofCompact SevenBitmap.row1125 SevenBitmap.bank1125 SevenBitmap.checked1125), (ofCompact SevenBitmap.row1230 SevenBitmap.bank1230 SevenBitmap.checked1230), (ofOriginal (liftPart0_3[3]'(by decide))), (ofCompact SevenBitmap.row821 SevenBitmap.bank821 SevenBitmap.checked821), (ofCompact SevenBitmap.row1125 SevenBitmap.bank1125 SevenBitmap.checked1125), (ofCompact SevenBitmap.row1230 SevenBitmap.bank1230 SevenBitmap.checked1230)]

private theorem alignedRows33 :
    localRows33.map SemanticReceipt.core = localKeys33.map (fun c => c % 2^36) := by rfl

private def localPlan33 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[24]'(by decide), batch0[28]'(by decide), batch0[43]'(by decide),
  batch0[62]'(by decide), batch1[14]'(by decide), batch1[23]'(by decide), batch1[36]'(by decide), batch1[39]'(by decide), batch1[47]'(by decide),
  batch1[48]'(by decide), batch1[54]'(by decide), batch2[16]'(by decide), batch2[37]'(by decide), batch2[62]'(by decide), batch4[23]'(by decide),
  batch4[35]'(by decide), batch6[27]'(by decide), batch6[36]'(by decide), batch7[0]'(by decide), batch7[20]'(by decide), batch7[45]'(by decide),
  batch8[13]'(by decide), batch10[60]'(by decide), batch11[21]'(by decide), batch11[44]'(by decide), batch11[51]'(by decide), batch11[60]'(by decide),
  batch12[61]'(by decide), batch13[36]'(by decide), batch14[4]'(by decide), batch14[29]'(by decide), batch15[6]'(by decide), batch15[11]'(by decide),
  batch15[30]'(by decide), batch15[47]'(by decide), batch16[29]'(by decide), batch16[53]'(by decide), batch17[17]'(by decide), batch17[35]'(by decide),
  batch19[16]'(by decide), batch24[53]'(by decide), batch25[33]'(by decide), batch27[0]'(by decide), batch27[49]'(by decide), batch37[52]'(by decide),
  batch38[24]'(by decide), batch38[39]'(by decide), batch40[36]'(by decide), batch43[31]'(by decide), batch47[7]'(by decide), batch51[3]'(by decide),
  batch51[39]'(by decide), batch53[51]'(by decide), batch55[43]'(by decide)
]
  ears := group54_sharedEarTable
  accepted := localKeys33.contains
  exactCore := true

private def localIndex33 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615540759, 3, [4, 7, 8, 9], 24⟩, ⟨4433615802903, 3, [5, 7, 8, 9], 24⟩, ⟨4433632059927, 3, [0, 4, 8, 9], 24⟩,
  ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩, ⟨4437910250007, 3, [0, 7], 25⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4442221986327, 3, [4, 7, 8, 9], 31⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩,
  ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨5533126906391, 2, [3, 5, 7, 8, 9], 16⟩, ⟨22025818096151, 2, [2, 4, 7, 8, 9], 13⟩, ⟨4433615286815, 3, [1, 4, 8, 9], 16⟩, ⟨4433615811095, 2, [1, 3, 4, 5, 8], 29⟩,
  ⟨4433616065047, 3, [4, 5, 7, 8], 33⟩, ⟨4433632317975, 3, [0, 4, 8], 28⟩, ⟨4433632580119, 3, [5, 6, 7, 8], 31⟩, ⟨4433648833055, 3, [4, 5, 8, 9], 27⟩, ⟨4433649357335, 3, [5, 6, 7, 8], 29⟩, ⟨4433665868311, 3, [0, 5, 6, 8], 30⟩,
  ⟨4433682911767, 2, [3, 4, 5, 6, 8], 26⟩, ⟨4435762762263, 3, [0, 4, 8, 9], 27⟩, ⟨4435763024407, 3, [4, 7, 8], 26⟩, ⟨4435779539479, 3, [0, 4, 8], 30⟩, ⟨4435796316695, 2, [1, 4, 5, 6, 8], 25⟩, ⟨4435829871127, 3, [0, 4, 6, 8], 28⟩,
  ⟨4437910770199, 3, [3, 5, 7, 8], 39⟩, ⟨4437943800343, 3, [3, 6, 7, 8], 27⟩, ⟨4438983987735, 3, [0, 7], 25⟩, ⟨4442205221399, 3, [0, 3, 4, 9], 19⟩, ⟨4442255540759, 3, [4, 6, 7, 8], 31⟩, ⟨4442289095191, 3, [4, 6, 7, 8], 31⟩,
  ⟨4444352696855, 3, [0, 4, 7], 25⟩, ⟨4446500180503, 3, [3, 4, 6, 7], 31⟩, ⟨4450795672087, 2, [3, 4, 5, 7, 8], 22⟩, ⟨4450862252575, 3, [2, 6, 7, 8], 23⟩, ⟨4452942631447, 3, [0, 4, 7], 32⟩, ⟨4455157219863, 3, [0, 6, 7, 8], 28⟩,
  ⟨22034391253535, 3, [1, 6, 9], 16⟩, ⟨4433632326167, 3, [0, 4, 8], 30⟩, ⟨4433648841239, 3, [4, 5, 6, 8], 39⟩, ⟨4433682395679, 3, [1, 4, 8, 9], 19⟩, ⟨4433715941919, 3, [4, 5, 6, 8], 27⟩, ⟨4442205471263, 3, [1, 4, 7], 28⟩,
  ⟨4442238767647, 3, [4, 6, 7, 8], 31⟩, ⟨4442272322079, 3, [4, 6, 7, 8], 19⟩, ⟨4450795155999, 3, [1, 4, 7, 8], 32⟩, ⟨4459385082399, 3, [4, 5, 6, 7], 20⟩, ⟨4433699172887, 3, [0, 4, 6, 8], 35⟩, ⟨4435763024407, 3, [0, 4, 8], 35⟩,
  ⟨4437910250007, 3, [0, 6, 7], 33⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708560290327, 2, [5, 6, 7, 8, 9], 22⟩
]

private theorem localIndexSound33 : checkSeedIndex localPlan33 localIndex33 = true :=
  index_of_summary_map localPlan33 (by decide +kernel)

private def localTags33 : Array Nat :=
  #[
  3160818821779622307883271846162057882137265992555626500, 103251955757464366381309142349703808483994625101682442274, 3927078284404075429324747543578955646950096028358804535, 3262539426681677381262413454552396831630106003728236587,
  103349243628188922223906279528117315939716176645114363940, 392324863863262904649380632246246535957053438800898953230, 4501774342851750494954812324396248732581531631331967009, 3831295851576018959288664476114218324920091497198978102,
  392324863863262906031653215294959173789396142440254734377, 3065036480341417222457352344956597730434591688340017189, 103443517700005699912715592264788085399966376207310782497, 3639730985919905700227097504386560867079095230217520182,
  3639730985919905678928013104577131225396122929503207463, 392420706217924656307629849519703409617205369402496122919, 394330311473871207345071530289627078900317687070127558669, 3256601254607680139049144347948812197195299023900905472,
  103349243627586802103545952703295851546354670884452892708, 3166774531605663321416088423796674306273362182471290894, 103257895300118479170768722124863967458186506811537096738, 3160818821781016466070825919424351000545997610443211831,
  103257895300118479170768722124863967458186506811537096738, 3543948553069548484976586128343231458999249174593930295, 397592818679186341616289093251564964362909127210378395686, 3448164658739854662753715037605299934033807794525507640,
  2490341791984623557875315045030558327220143103980605461, 394623598406198621291666590481135372804349810777484427295, 392606253990397082379418389884082905435939304982531280918, 392606254080984092963974451045920600439473483323841712128,
  392324849157681805507717481931281825612425115492558376960, 2298771080232755931311427152347616651709815376441184268, 3927078284404075429324747538668223777602414632341471257, 3639730985919905700284212769830443970992930689838944272,
  3448164658739854683902266562414570231148625621644541991, 3639730985919905678927973802494241449877567518372007961, 3735513418747962489247071406827832346679120943955902503, 2400574991373487416555410137594620949861535028191756328,
  392797815933006704818177836057495905834463643487816319002, 2969248110027757063384221852720503050048728863951491072, 396539216371292277486031056469004782347435391832106795040, 270852493355
]

private theorem localCoverage33 :
    indexedCliqueCoverage localPlan33 localIndex33 4433615278607 35183551869503 localTags33 = true := by decide +kernel

theorem localCovered33 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615278607 x) (upper : packedSubset x 35183551869503)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan33 localIndex33 localIndexSound33
    localCoverage33 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows33 kept (equal rfl ▸ correct) noClique absent

private def localKeys34 : List Nat := [4433615278871, 4433615278903, 4433632056087, 4433632056119]

private def localRows34 : List SemanticReceipt := [(ofOriginal (liftPart1_0[0]'(by decide))), (ofCompact SevenBitmap.row248 SevenBitmap.bank248 SevenBitmap.checked248), (ofCompact SevenBitmap.row236 SevenBitmap.bank236 SevenBitmap.checked236), (ofCompact SevenBitmap.row238 SevenBitmap.bank238 SevenBitmap.checked238)]

private theorem alignedRows34 :
    localRows34.map SemanticReceipt.core = localKeys34.map (fun c => c % 2^36) := by rfl

private def localPlan34 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[10]'(by decide), batch0[24]'(by decide), batch0[28]'(by decide),
  batch0[58]'(by decide), batch0[62]'(by decide), batch1[14]'(by decide), batch1[22]'(by decide), batch1[23]'(by decide), batch1[36]'(by decide),
  batch1[47]'(by decide), batch1[48]'(by decide), batch1[55]'(by decide), batch1[58]'(by decide), batch2[10]'(by decide), batch2[13]'(by decide),
  batch2[27]'(by decide), batch2[29]'(by decide), batch3[63]'(by decide), batch4[21]'(by decide), batch4[35]'(by decide), batch6[4]'(by decide),
  batch6[25]'(by decide), batch6[34]'(by decide), batch7[1]'(by decide), batch7[4]'(by decide), batch7[20]'(by decide), batch7[39]'(by decide),
  batch7[54]'(by decide), batch8[13]'(by decide), batch8[29]'(by decide), batch10[62]'(by decide), batch11[44]'(by decide), batch11[51]'(by decide),
  batch11[58]'(by decide), batch12[55]'(by decide), batch12[61]'(by decide), batch13[25]'(by decide), batch13[33]'(by decide), batch14[26]'(by decide),
  batch14[60]'(by decide), batch15[44]'(by decide), batch16[5]'(by decide), batch16[7]'(by decide), batch16[10]'(by decide), batch16[25]'(by decide),
  batch16[29]'(by decide), batch16[54]'(by decide), batch16[56]'(by decide), batch17[27]'(by decide), batch17[39]'(by decide), batch25[30]'(by decide),
  batch27[52]'(by decide), batch37[53]'(by decide), batch37[58]'(by decide), batch38[25]'(by decide), batch38[27]'(by decide), batch38[41]'(by decide),
  batch38[42]'(by decide), batch47[17]'(by decide), batch51[3]'(by decide), batch51[4]'(by decide), batch51[39]'(by decide), batch53[51]'(by decide),
  batch55[43]'(by decide)
]
  ears := group54_sharedEarTable
  accepted := localKeys34.contains
  exactCore := true

private def localIndex34 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615282967, 3, [0, 4, 8, 9], 16⟩, ⟨4433615540759, 3, [4, 7, 8, 9], 24⟩, ⟨4433615802903, 3, [5, 7, 8, 9], 24⟩,
  ⟨4433682383639, 3, [0, 3, 8, 9], 19⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩, ⟨4437910242071, 3, [0, 3, 8, 9], 19⟩, ⟨4437910250007, 3, [0, 7], 25⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩,
  ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054232087, 3, [3, 7, 8, 9], 30⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533126902551, 3, [0, 3, 8, 9], 21⟩,
  ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨22025801319191, 3, [0, 3, 8, 9], 21⟩, ⟨4433615545111, 3, [0, 4, 5, 8], 37⟩, ⟨4433615807255, 2, [1, 3, 4, 5, 8], 29⟩, ⟨4433616065047, 3, [4, 5, 7, 8], 33⟩, ⟨4433632060183, 3, [1, 3, 4, 8], 29⟩,
  ⟨4433632314135, 3, [4, 7, 8], 30⟩, ⟨4433632576279, 3, [5, 6, 7, 8], 31⟩, ⟨4433648833079, 3, [4, 5, 8, 9], 27⟩, ⟨4433648833303, 3, [4, 5, 8, 9], 27⟩, ⟨4433649357335, 3, [5, 6, 7, 8], 29⟩, ⟨4433665606423, 3, [0, 3, 6, 8], 31⟩,
  ⟨4433682391831, 2, [1, 3, 4, 8, 9], 21⟩, ⟨4433682911767, 2, [3, 4, 5, 6, 8], 26⟩, ⟨4433699160855, 3, [3, 4, 8, 9], 27⟩, ⟨4435762762519, 3, [0, 4, 8], 26⟩, ⟨4435779539479, 3, [0, 4, 8], 30⟩, ⟨4435796316695, 2, [1, 4, 5, 6, 8], 25⟩,
  ⟨4435829867287, 3, [0, 6, 7, 8], 31⟩, ⟨4437910504215, 2, [0, 3, 5, 7, 8], 24⟩, ⟨4437910770199, 3, [3, 5, 7, 8], 39⟩, ⟨4437927019287, 3, [2, 5, 6, 8], 43⟩, ⟨4437943796503, 3, [0, 3, 5, 8], 27⟩, ⟨4442205213463, 3, [3, 4, 8, 9], 23⟩,
  ⟨4442221986583, 2, [1, 3, 4, 6, 8], 23⟩, ⟨4446500176663, 3, [0, 3, 7, 8], 35⟩, ⟨4450795147831, 3, [4, 7, 8, 9], 28⟩, ⟨4450795148055, 3, [3, 4, 7, 8], 21⟩, ⟨4450795152151, 2, [1, 3, 4, 7, 8], 22⟩, ⟨4450795406103, 3, [0, 5, 7, 8], 29⟩,
  ⟨4450795672087, 2, [3, 4, 5, 7, 8], 22⟩, ⟨4450862252599, 3, [0, 6, 7, 8], 27⟩, ⟨4450862252823, 2, [0, 3, 6, 7, 8], 22⟩, ⟨4455090111255, 3, [0, 3, 7, 8], 27⟩, ⟨4459385078551, 3, [0, 3, 7, 8], 37⟩, ⟨4433648837399, 2, [1, 3, 4, 6, 8], 28⟩,
  ⟨4433715942167, 3, [4, 5, 6, 8], 27⟩, ⟨4442205471287, 3, [0, 4, 7], 28⟩, ⟨4442205475351, 3, [4, 7, 8], 30⟩, ⟨4442238767671, 3, [4, 6, 7, 8], 31⟩, ⟨4442238767895, 3, [4, 6, 7, 8], 31⟩, ⟨4442272322327, 3, [3, 4, 6, 8], 23⟩,
  ⟨4442272326423, 2, [1, 3, 4, 6, 8], 24⟩, ⟨4433715942167, 3, [3, 4, 6, 8], 31⟩, ⟨4435763024407, 3, [0, 4, 8], 35⟩, ⟨4434689544727, 3, [0, 7, 8], 35⟩, ⟨4437910250007, 3, [0, 6, 7], 33⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩,
  ⟨4708560290327, 2, [5, 6, 7, 8, 9], 22⟩
]

private theorem localIndexSound34 : checkSeedIndex localPlan34 localIndex34 = true :=
  index_of_summary_map localPlan34 (by decide +kernel)

private def localTags34 : Array Nat :=
  #[
  3160818821779622307883271846162057882137265992555692036, 102683215318300320172496014804421932379461558264448417826, 396245930899954951006611412039322764195391594074041549873, 397209674400563833523438080827334088565635133246446768128,
  393761560894915132988998346743454075662600215755189456939, 392893601288903552875013694164175248637545438829287182336, 3256601254607680139049469500324144366397582796346429505, 3065036388862362878476486694674697706174201008693641252,
  394138765608003992732564543977362358667645953446512820257, 2975244742903188466907285931774716024005768600326571056, 2304772097656308021079852270609917592992871492947607584, 395964537850864233717202398405145746300838476182988652569,
  3256601254607680139049144342970379948136144568993124360, 3160818821779622329057783671847803088287545885850861604, 1730076039097120041817652910950553184202599365337153570, 3735513418747962489246745536482261419576510792636825619,
  3448164750374999612240105940732550286887542146388787240, 392324888618226013442096273430772384639058706618831081513, 2298771080231360433309107656539017070589336640250712110, 3927078284404075429324747538668223777602414632341471257,
  3454101369312214233755737614536792561930378455571759147, 3639730985919905678928299910525433377663958059665330220, 3160818821781018507796184395332841335585073037444710439, 3262611039972001331590089053901577602201621925416140834,
  392893602750427491291402702367256073445991362120089403428, 3160818821779622329208361073041444308966725246439723024, 2969248110029163471757432595948661530122781278934925346, 4501769958324537076477600872235381652551101162167795744,
  395581454887559806380066101960099183040888641387408396306, 395102542723464137430252249707565387924295494677582315551, 393378505700143193422906339138665404612967714025658449944, 3160818821779622307883271846162133570285361756228227110,
  3065036388863750550010328973527763710285277573299830818, 394432061308605311517491554238229827544889668789531181089, 108
]

private theorem localCoverage34 :
    indexedCliqueCoverage localPlan34 localIndex34 4433615278855 35183551869751 localTags34 = true := by decide +kernel

theorem localCovered34 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615278855 x) (upper : packedSubset x 35183551869751)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan34 localIndex34 localIndexSound34
    localCoverage34 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows34 kept (equal rfl ▸ correct) noClique absent

private def localKeys35 : List Nat := [4433615278879, 4433632056095]

private def localRows35 : List SemanticReceipt := [(ofOriginal (liftPart1_0[1]'(by decide))), (ofCompact SevenBitmap.row237 SevenBitmap.bank237 SevenBitmap.checked237)]

private theorem alignedRows35 :
    localRows35.map SemanticReceipt.core = localKeys35.map (fun c => c % 2^36) := by rfl

private def localPlan35 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[10]'(by decide), batch0[24]'(by decide), batch0[28]'(by decide),
  batch0[58]'(by decide), batch0[62]'(by decide), batch1[22]'(by decide), batch1[36]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide),
  batch1[54]'(by decide), batch2[13]'(by decide), batch2[29]'(by decide), batch3[63]'(by decide), batch4[21]'(by decide), batch4[35]'(by decide),
  batch6[4]'(by decide), batch6[25]'(by decide), batch6[34]'(by decide), batch7[0]'(by decide), batch7[20]'(by decide), batch7[39]'(by decide),
  batch7[54]'(by decide), batch8[13]'(by decide), batch8[29]'(by decide), batch10[62]'(by decide), batch11[44]'(by decide), batch11[51]'(by decide),
  batch11[58]'(by decide), batch12[55]'(by decide), batch12[61]'(by decide), batch13[25]'(by decide), batch13[33]'(by decide), batch14[26]'(by decide),
  batch14[60]'(by decide), batch15[44]'(by decide), batch16[7]'(by decide), batch16[10]'(by decide), batch16[25]'(by decide), batch16[29]'(by decide),
  batch16[56]'(by decide), batch17[27]'(by decide), batch17[39]'(by decide), batch25[30]'(by decide), batch37[52]'(by decide), batch38[24]'(by decide),
  batch38[42]'(by decide), batch47[17]'(by decide), batch51[0]'(by decide), batch51[3]'(by decide), batch51[4]'(by decide), batch51[39]'(by decide),
  batch53[51]'(by decide), batch55[43]'(by decide)
]
  ears := group54_sharedEarTable
  accepted := localKeys35.contains
  exactCore := true

private def localIndex35 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615282967, 3, [0, 4, 8, 9], 16⟩, ⟨4433615540759, 3, [4, 7, 8, 9], 24⟩, ⟨4433615802903, 3, [5, 7, 8, 9], 24⟩,
  ⟨4433682383639, 3, [0, 3, 8, 9], 19⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4437910242071, 3, [0, 3, 8, 9], 19⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩,
  ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨5533126902551, 3, [0, 3, 8, 9], 21⟩, ⟨22025801319191, 3, [0, 3, 8, 9], 21⟩, ⟨4433615545111, 3, [0, 4, 5, 8], 37⟩, ⟨4433615807255, 2, [1, 3, 4, 5, 8], 29⟩, ⟨4433616065047, 3, [4, 5, 7, 8], 33⟩,
  ⟨4433632060183, 3, [1, 3, 4, 8], 29⟩, ⟨4433632314135, 3, [4, 7, 8], 30⟩, ⟨4433632576279, 3, [5, 6, 7, 8], 31⟩, ⟨4433648833055, 3, [4, 5, 8, 9], 27⟩, ⟨4433649357335, 3, [5, 6, 7, 8], 29⟩, ⟨4433665606423, 3, [0, 3, 6, 8], 31⟩,
  ⟨4433682391831, 2, [1, 3, 4, 8, 9], 21⟩, ⟨4433682911767, 2, [3, 4, 5, 6, 8], 26⟩, ⟨4433699160855, 3, [3, 4, 8, 9], 27⟩, ⟨4435762762519, 3, [0, 4, 8], 26⟩, ⟨4435779539479, 3, [0, 4, 8], 30⟩, ⟨4435796316695, 2, [1, 4, 5, 6, 8], 25⟩,
  ⟨4435829867287, 3, [0, 6, 7, 8], 31⟩, ⟨4437910504215, 2, [0, 3, 5, 7, 8], 24⟩, ⟨4437910770199, 3, [3, 5, 7, 8], 39⟩, ⟨4437927019287, 3, [2, 5, 6, 8], 43⟩, ⟨4437943796503, 3, [0, 3, 5, 8], 27⟩, ⟨4442205213463, 3, [3, 4, 8, 9], 23⟩,
  ⟨4442221986583, 2, [1, 3, 4, 6, 8], 23⟩, ⟨4446500176663, 3, [0, 3, 7, 8], 35⟩, ⟨4450795148055, 3, [3, 4, 7, 8], 21⟩, ⟨4450795152151, 2, [1, 3, 4, 7, 8], 22⟩, ⟨4450795406103, 3, [0, 5, 7, 8], 29⟩, ⟨4450795672087, 2, [3, 4, 5, 7, 8], 22⟩,
  ⟨4450862252823, 2, [0, 3, 6, 7, 8], 22⟩, ⟨4455090111255, 3, [0, 3, 7, 8], 27⟩, ⟨4459385078551, 3, [0, 3, 7, 8], 37⟩, ⟨4433648837399, 2, [1, 3, 4, 6, 8], 28⟩, ⟨4442205471263, 3, [1, 4, 7], 28⟩, ⟨4442238767647, 3, [4, 6, 7, 8], 31⟩,
  ⟨4442272326423, 2, [1, 3, 4, 6, 8], 24⟩, ⟨4433715942167, 3, [3, 4, 6, 8], 31⟩, ⟨4435762766615, 3, [0, 3, 4, 8], 33⟩, ⟨4435763024407, 3, [0, 4, 8], 35⟩, ⟨4434689544727, 3, [0, 7, 8], 35⟩, ⟨4437910250007, 3, [0, 6, 7], 33⟩,
  ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708560290327, 2, [5, 6, 7, 8, 9], 22⟩
]

private theorem localIndexSound35 : checkSeedIndex localPlan35 localIndex35 = true :=
  index_of_summary_map localPlan35 (by decide +kernel)

private def localTags35 : Array Nat :=
  #[
  3160818821779622307883271846162057882137265992555626500, 103257893838616841839865803921179134741903487155604553762, 3262539426659389205425218591737376238396101541516608567, 397497028915679270655937323223867159971038053821610917924,
  3543948553069548463693038371251206308075987905524011009, 392324895925734200117925565041663263582144890006038577190, 397592877206824121796693337290797175569705411555306311722, 394330311473871207345071530289627078918764431148132077580,
  3256601254607680139049144347952438993101731405769674752, 103349243627564501358347422080154315828082022522946912292, 3160818821781016806332425633644827028406492221834399757, 2490341791984622196652710694843940976648958815712313378,
  394719445145121020726357944473009624206312369330759663647, 392702034961701200433065786573279799759915476177667756054, 3448164658739854662753715037581121712795050087488688128, 2298771080232755591008290098193660028242682759541166084,
  3927078284404075429324747538668223777602414632341471257, 3448164750218894395834814688229059844928072424135786539, 392324879849216189456678764208663388654967341330231988259, 92166282914620523414170955398561094344660210421799
]

private theorem localCoverage35 :
    indexedCliqueCoverage localPlan35 localIndex35 4433615278863 35183551869759 localTags35 = true := by decide +kernel

theorem localCovered35 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615278863 x) (upper : packedSubset x 35183551869759)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan35 localIndex35 localIndexSound35
    localCoverage35 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows35 kept (equal rfl ▸ correct) noClique absent

private def localKeys36 : List Nat := [4433615278743, 4433682387607, 4437910246039, 4437977354903]

private def localRows36 : List SemanticReceipt := [(ofCompact SevenBitmap.row12 SevenBitmap.bank12 SevenBitmap.checked12), (ofCompact SevenBitmap.row337 SevenBitmap.bank337 SevenBitmap.checked337), (ofCompact SevenBitmap.row823 SevenBitmap.bank823 SevenBitmap.checked823), (ofCompact SevenBitmap.row872 SevenBitmap.bank872 SevenBitmap.checked872)]

private theorem alignedRows36 :
    localRows36.map SemanticReceipt.core = localKeys36.map (fun c => c % 2^36) := by rfl

private def localPlan36 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[8]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide),
  batch0[41]'(by decide), batch1[4]'(by decide), batch1[23]'(by decide), batch1[42]'(by decide), batch1[48]'(by decide), batch1[49]'(by decide),
  batch1[55]'(by decide), batch1[58]'(by decide), batch2[10]'(by decide), batch2[12]'(by decide), batch2[28]'(by decide), batch2[50]'(by decide),
  batch2[54]'(by decide), batch3[0]'(by decide), batch3[55]'(by decide), batch3[61]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide),
  batch4[20]'(by decide), batch5[59]'(by decide), batch6[2]'(by decide), batch7[2]'(by decide), batch7[3]'(by decide), batch7[20]'(by decide),
  batch7[49]'(by decide), batch7[52]'(by decide), batch10[52]'(by decide), batch10[61]'(by decide), batch11[49]'(by decide), batch11[57]'(by decide),
  batch12[32]'(by decide), batch13[36]'(by decide), batch14[24]'(by decide), batch14[25]'(by decide), batch15[47]'(by decide), batch15[59]'(by decide),
  batch16[6]'(by decide), batch16[9]'(by decide), batch16[55]'(by decide), batch20[60]'(by decide), batch25[25]'(by decide), batch25[29]'(by decide),
  batch25[33]'(by decide), batch27[51]'(by decide), batch34[31]'(by decide), batch38[26]'(by decide), batch38[40]'(by decide), batch43[32]'(by decide),
  batch51[38]'(by decide), batch51[39]'(by decide), batch53[51]'(by decide), batch55[43]'(by decide)
]
  ears := group54_sharedEarTable
  accepted := localKeys36.contains
  exactCore := true

private def localIndex36 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615278735, 3, [3, 4, 8, 9], 24⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4437910250007, 3, [0, 7], 25⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩,
  ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054232087, 3, [3, 7, 8, 9], 30⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533126902423, 3, [5, 8, 9], 19⟩, ⟨22025801319063, 2, [3, 4, 5, 7, 9], 13⟩, ⟨4433615278775, 3, [3, 4, 8, 9], 16⟩,
  ⟨4433615282871, 2, [0, 3, 4, 8, 9], 21⟩, ⟨4433615286935, 2, [0, 3, 4, 8, 9], 21⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433615540887, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433615803023, 3, [3, 4, 5, 8], 35⟩, ⟨4433615803031, 3, [3, 4, 5, 8], 27⟩,
  ⟨4433615807127, 2, [3, 4, 5, 6, 7], 29⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632055959, 3, [3, 5, 6, 8], 35⟩, ⟨4433648833167, 3, [3, 5, 6, 8], 35⟩, ⟨4433648833175, 2, [3, 4, 5, 8, 9], 21⟩, ⟨4433649357335, 3, [5, 6, 7, 8], 29⟩,
  ⟨4433682383543, 3, [0, 3, 8, 9], 19⟩, ⟨4433682387599, 3, [3, 4, 6, 8], 27⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762762391, 3, [3, 7], 25⟩, ⟨4435796312727, 3, [0, 5, 6], 26⟩, ⟨4435829867159, 2, [2, 3, 4, 5, 6], 25⟩,
  ⟨4437910241975, 3, [3, 7, 8, 9], 19⟩, ⟨4437943800343, 3, [3, 6, 7, 8], 27⟩, ⟨4442205213327, 3, [3, 4, 7, 8], 31⟩, ⟨4442205213335, 2, [3, 4, 7, 8, 9], 21⟩, ⟨4446500180503, 3, [3, 4, 6, 7], 31⟩, ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩,
  ⟨4450795147927, 2, [3, 4, 7, 8, 9], 21⟩, ⟨4450795152023, 2, [3, 4, 5, 6, 7], 22⟩, ⟨4450862252695, 2, [3, 4, 5, 6, 7], 22⟩, ⟨4433615803063, 3, [3, 4, 5, 8], 31⟩, ⟨4433648833207, 3, [3, 5, 6, 8], 27⟩, ⟨4433648837287, 3, [1, 3, 4, 8], 29⟩,
  ⟨4433648841239, 3, [4, 5, 6, 8], 39⟩, ⟨4433715942039, 3, [3, 4, 5, 6, 8], 39⟩, ⟨4435762766471, 3, [0, 6, 7], 33⟩, ⟨4442238767767, 2, [3, 4, 6, 7, 8], 24⟩, ⟨4442272322199, 2, [3, 4, 6, 7, 8], 24⟩, ⟨4459385082519, 2, [3, 4, 5, 6, 7], 23⟩,
  ⟨4437910250151, 3, [0, 3, 8], 26⟩, ⟨4437910250007, 3, [0, 6, 7], 33⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708560290327, 2, [5, 6, 7, 8, 9], 22⟩
]

private theorem localIndexSound36 : checkSeedIndex localPlan36 localIndex36 = true :=
  index_of_summary_map localPlan36 (by decide +kernel)

private def localTags36 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 393851422694091638571622353909771675695717439861103394849, 3448164749349179603808498177893085497272437113988645936, 4118641688536249953008549040915959535464173055672061991,
  396341711961844700480132830664676449538053531219813924908, 3831295851576018959288342646390428755272139727765508096, 392324863863262887996692960306702991403681425345884127273, 4214425582865943753947872057650424778259874019309522988,
  395677237320410159171692573877263750027818545977291178031, 395581451964757237744482308423411163461412006596242767898, 2394559359065967588086653285000528410435840169869971505, 394138749531264368458277132285477532397818204345925042202,
  396443426630218710167223122967982811515391887271321604096, 2394559359065967566777466581426738679026567410789847092, 393947194896296728297913074072275858118480919578479099930, 396251864688056488963899267209711845512009645195757749297,
  396251864687455750751612884378391426356328079350284025889, 397688623011323528043096317083327268376060511979030188072, 3831295851576018959288342646390504683226483228918157313, 397018179595932381050594589798121393731667271070279143454,
  3256601254607680139049144342970379946981252705190481945, 2975243281736061973637654013152515279613769745496670244, 394719437837612849724889350331547356725605712103284473888, 3065036388862362857052744223633632370134420636575207448,
  393378439842027104097839170511295535758747509448341848097, 1819864762099019842132274392991796836368970754275282953, 395964534927035832482791342815953041399536486826003464216, 394432035002021853103924401098340056092035643324797943841,
  3160818821779622307883271846162057882137265992821379077, 393186873605521884420035145569982921871920184249364512802, 21459077858058788894662501546627537768486
]

private theorem localCoverage36 :
    indexedCliqueCoverage localPlan36 localIndex36 4433615278727 35183551869631 localTags36 = true := by decide +kernel

theorem localCovered36 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615278727 x) (upper : packedSubset x 35183551869631)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan36 localIndex36 localIndexSound36
    localCoverage36 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows36 kept (equal rfl ▸ correct) noClique absent

private def localKeys37 : List Nat := []

private def localRows37 : List SemanticReceipt := []

private theorem alignedRows37 :
    localRows37.map SemanticReceipt.core = localKeys37.map (fun c => c % 2^36) := by rfl

private def localPlan37 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[8]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide),
  batch0[41]'(by decide), batch0[58]'(by decide), batch1[4]'(by decide), batch1[22]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide),
  batch1[58]'(by decide), batch2[12]'(by decide), batch2[13]'(by decide), batch2[52]'(by decide), batch2[56]'(by decide), batch3[61]'(by decide),
  batch4[15]'(by decide), batch4[16]'(by decide), batch4[20]'(by decide), batch5[61]'(by decide), batch7[2]'(by decide), batch7[20]'(by decide),
  batch7[52]'(by decide), batch8[13]'(by decide), batch10[55]'(by decide), batch14[24]'(by decide), batch14[25]'(by decide), batch15[44]'(by decide),
  batch15[63]'(by decide), batch16[9]'(by decide), batch16[55]'(by decide), batch17[27]'(by decide), batch17[39]'(by decide), batch25[27]'(by decide),
  batch25[30]'(by decide), batch27[51]'(by decide), batch38[40]'(by decide), batch51[39]'(by decide), batch53[51]'(by decide), batch55[43]'(by decide)
]
  ears := group54_sharedEarTable
  accepted := localKeys37.contains
  exactCore := true

private def localIndex37 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615278735, 3, [3, 4, 8, 9], 24⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433682383639, 3, [0, 3, 8, 9], 19⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4437910242071, 3, [0, 3, 8, 9], 19⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩,
  ⟨4571054232087, 3, [3, 7, 8, 9], 30⟩, ⟨5533126902423, 3, [5, 8, 9], 19⟩, ⟨5533126902551, 3, [0, 3, 8, 9], 21⟩, ⟨4433615278999, 3, [3, 4, 8, 9], 16⟩, ⟨4433615283095, 2, [0, 3, 4, 8, 9], 21⟩, ⟨4433615540887, 2, [3, 4, 5, 7, 8], 30⟩,
  ⟨4433615803023, 3, [3, 4, 5, 8], 35⟩, ⟨4433615803031, 3, [3, 4, 5, 8], 27⟩, ⟨4433615807127, 2, [3, 4, 5, 6, 7], 29⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433648833167, 3, [3, 5, 6, 8], 35⟩, ⟨4433649357335, 3, [5, 6, 7, 8], 29⟩,
  ⟨4433682387599, 3, [3, 4, 6, 8], 27⟩, ⟨4433682911767, 2, [3, 4, 5, 6, 8], 26⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4442205213327, 3, [3, 4, 7, 8], 31⟩, ⟨4442205213335, 2, [3, 4, 7, 8, 9], 21⟩, ⟨4446500176663, 3, [0, 3, 7, 8], 35⟩,
  ⟨4450795144087, 3, [0, 3, 7, 8], 23⟩, ⟨4450795152023, 2, [3, 4, 5, 6, 7], 22⟩, ⟨4450862252695, 2, [3, 4, 5, 6, 7], 22⟩, ⟨4455090111255, 3, [0, 3, 7, 8], 27⟩, ⟨4459385078551, 3, [0, 3, 7, 8], 37⟩, ⟨4433648833431, 3, [3, 5, 6, 8], 27⟩,
  ⟨4433648837399, 2, [1, 3, 4, 6, 8], 28⟩, ⟨4433715942039, 3, [3, 4, 5, 6, 8], 39⟩, ⟨4442272322199, 2, [3, 4, 6, 7, 8], 24⟩, ⟨4437910250007, 3, [0, 6, 7], 33⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708560290327, 2, [5, 6, 7, 8, 9], 22⟩
]

private theorem localIndexSound37 : checkSeedIndex localPlan37 localIndex37 = true :=
  index_of_summary_map localPlan37 (by decide +kernel)

private def localTags37 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 392516425738433675026169189219115271812135081949920362529, 3448164658741249161000368445441675207336877701544546305, 2975234512168716635997943374537966654506732567700832293,
  392324862401761263596478364800641347457313449201302044704, 396156104177061671057694849838474743235290989632709595168, 2394559450455821673677394218253256172707581013439287337, 2969248110027757063383897413362365568606496004301324314,
  395294054974502391287859095193205955681977533953717895200, 396060358282333447036910681265870899857734991402591981607, 2298771080231360411963249400784649619329937051715112986, 3166797915854868429226755124867118282591702442789437465,
  392803776027403175451131497121564401213803365534108221474, 3448164658739854662753715032651046163324459491512881156, 393091132094919464827778676845423911190736169475362197507, 1819864762097626385834539506261123469680484808572534815,
  394910945703946863026389060583915143651082491358868996120, 394432037924956831733564928897688724281017943815266369569, 1440000102767789215750
]

private theorem localCoverage37 :
    indexedCliqueCoverage localPlan37 localIndex37 4433615278983 35183551869887 localTags37 = true := by decide +kernel

theorem localCovered37 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615278983 x) (upper : packedSubset x 35183551869887)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan37 localIndex37 localIndexSound37
    localCoverage37 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows37 kept (equal rfl ▸ correct) noClique absent

private def localKeys38 : List Nat := []

private def localRows38 : List SemanticReceipt := []

private theorem alignedRows38 :
    localRows38.map SemanticReceipt.core = localKeys38.map (fun c => c % 2^36) := by rfl

private def localPlan38 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch2[51]'(by decide), batch2[55]'(by decide), batch3[55]'(by decide), batch3[56]'(by decide), batch5[59]'(by decide),
  batch5[60]'(by decide), batch10[52]'(by decide), batch10[53]'(by decide), batch15[47]'(by decide), batch15[59]'(by decide), batch15[60]'(by decide),
  batch20[60]'(by decide), batch20[61]'(by decide), batch25[26]'(by decide), batch26[59]'(by decide), batch37[25]'(by decide)
]
  ears := group54_sharedEarTable
  accepted := localKeys38.contains
  exactCore := true

private def localIndex38 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615278679, 3, [3, 4, 8, 9], 24⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4446500180503, 3, [3, 4, 6, 7], 31⟩, ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩,
  ⟨4433615803063, 3, [3, 4, 5, 8], 31⟩, ⟨4433615802967, 3, [3, 4, 5, 8], 35⟩, ⟨4433648833111, 3, [3, 5, 6, 8], 35⟩, ⟨4433682387543, 3, [3, 4, 6, 8], 27⟩, ⟨4442205213271, 3, [3, 4, 7, 8], 31⟩
]

private theorem localIndexSound38 : checkSeedIndex localPlan38 localIndex38 = true :=
  index_of_summary_map localPlan38 (by decide +kernel)

private def localTags38 : Array Nat :=
  #[
  2394559359065967566777140790297240270102682377401466887, 3256601345596107561114627336942201133329001747186647066, 392516412652623998429368373415350214542373032538761396260, 392414692047788846272123596505689116787986962591989760013,
  2975206743191584618377444983691459942007359368650690560, 103768288821696724594508868743059149303760187494415
]

private theorem localCoverage38 :
    indexedCliqueCoverage localPlan38 localIndex38 4433615278663 35183551869951 localTags38 = true := by decide +kernel

theorem localCovered38 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615278663 x) (upper : packedSubset x 35183551869951)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan38 localIndex38 localIndexSound38
    localCoverage38 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows38 kept (equal rfl ▸ correct) noClique absent

private def localKeys39 : List Nat := []

private def localRows39 : List SemanticReceipt := []

private theorem alignedRows39 :
    localRows39.map SemanticReceipt.core = localKeys39.map (fun c => c % 2^36) := by rfl

private def localPlan39 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group54_sharedEarTable
  accepted := localKeys39.contains
  exactCore := true

private def localIndex39 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound39 : checkSeedIndex localPlan39 localIndex39 = true :=
  index_of_summary_map localPlan39 (by decide +kernel)

private def localTags39 : Array Nat :=
  #[
  46
]

private theorem localCoverage39 :
    indexedCliqueCoverage localPlan39 localIndex39 4433615276551 35183551867431 localTags39 = true := by decide +kernel

theorem localCovered39 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615276551 x) (upper : packedSubset x 35183551867431)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan39 localIndex39 localIndexSound39
    localCoverage39 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows39 kept (equal rfl ▸ correct) noClique absent

private def localKeys40 : List Nat := [4433615276567, 4433615538711, 4433615800855, 4433632053783, 4433682385431, 4433699162647, 4437910243863, 4437927021079, 4437977352727, 4437994129943, 4442205211159, 4442272320023, 4450795145751, 4450795407895, 4450795670039, 4459385080343]

private def localRows40 : List SemanticReceipt := [(ofOriginal (liftPart0_1[4]'(by decide))), (ofOriginal (liftPart5_0[0]'(by decide))), (ofCompact SevenBitmap.row1272 SevenBitmap.bank1272 SevenBitmap.checked1272), (ofCompact SevenBitmap.row226 SevenBitmap.bank226 SevenBitmap.checked226), (ofCompact SevenBitmap.row326 SevenBitmap.bank326 SevenBitmap.checked326), (ofCompact SevenBitmap.row380 SevenBitmap.bank380 SevenBitmap.checked380), (ofCompact SevenBitmap.row813 SevenBitmap.bank813 SevenBitmap.checked813), (ofCompact SevenBitmap.row837 SevenBitmap.bank837 SevenBitmap.checked837), (ofCompact SevenBitmap.row861 SevenBitmap.bank861 SevenBitmap.checked861), (ofCompact SevenBitmap.row882 SevenBitmap.bank882 SevenBitmap.checked882), (ofCompact SevenBitmap.row1032 SevenBitmap.bank1032 SevenBitmap.checked1032), (ofCompact SevenBitmap.row1062 SevenBitmap.bank1062 SevenBitmap.checked1062), (ofCompact SevenBitmap.row1122 SevenBitmap.bank1122 SevenBitmap.checked1122), (ofCompact SevenBitmap.row1145 SevenBitmap.bank1145 SevenBitmap.checked1145), (ofCompact SevenBitmap.row1154 SevenBitmap.bank1154 SevenBitmap.checked1154), (ofCompact SevenBitmap.row1234 SevenBitmap.bank1234 SevenBitmap.checked1234)]

private theorem alignedRows40 :
    localRows40.map SemanticReceipt.core = localKeys40.map (fun c => c % 2^36) := by rfl

private def localPlan40 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[49]'(by decide), batch0[62]'(by decide), batch1[7]'(by decide),
  batch1[14]'(by decide), batch1[18]'(by decide), batch1[26]'(by decide), batch1[35]'(by decide), batch1[36]'(by decide), batch1[47]'(by decide),
  batch1[48]'(by decide), batch1[57]'(by decide), batch1[60]'(by decide), batch1[61]'(by decide), batch1[63]'(by decide), batch2[0]'(by decide),
  batch2[3]'(by decide), batch2[4]'(by decide), batch2[5]'(by decide), batch2[15]'(by decide), batch2[31]'(by decide), batch4[34]'(by decide),
  batch6[26]'(by decide), batch6[35]'(by decide), batch7[19]'(by decide), batch8[12]'(by decide), batch11[20]'(by decide), batch11[43]'(by decide),
  batch11[50]'(by decide), batch11[59]'(by decide), batch12[60]'(by decide), batch13[35]'(by decide), batch14[3]'(by decide), batch14[62]'(by decide),
  batch15[46]'(by decide), batch16[58]'(by decide), batch17[16]'(by decide), batch17[28]'(by decide), batch17[35]'(by decide), batch53[51]'(by decide)
]
  ears := group54_sharedEarTable
  accepted := localKeys40.contains
  exactCore := true

private def localIndex40 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433648830999, 3, [0, 3, 8, 9], 21⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435762760215, 3, [0, 7, 8, 9], 21⟩,
  ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩, ⟨4435796312599, 3, [0, 3, 4, 9], 26⟩, ⟨4437910503959, 3, [2, 7, 8, 9], 27⟩, ⟨4442205471255, 3, [0, 4, 7], 23⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩,
  ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054230039, 3, [3, 4, 7, 9], 14⟩, ⟨4571054490135, 3, [5, 7, 8, 9], 21⟩, ⟨4571054752279, 3, [3, 5, 7, 9], 21⟩, ⟨4571087782423, 2, [0, 3, 5, 8, 9], 19⟩, ⟨4571121336855, 2, [0, 3, 4, 8, 9], 19⟩,
  ⟨4575349195287, 2, [2, 3, 7, 8, 9], 19⟩, ⟨4579644162583, 2, [0, 3, 7, 8, 9], 19⟩, ⟨4588234097175, 2, [0, 3, 7, 8, 9], 19⟩, ⟨5533126904343, 2, [3, 5, 7, 8, 9], 16⟩, ⟨22025801320983, 3, [3, 4, 7, 9], 19⟩, ⟨4433616062999, 2, [3, 4, 5, 7, 9], 21⟩,
  ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩, ⟨4433632578055, 3, [3, 4, 6, 8], 31⟩, ⟨4433649355287, 3, [3, 5, 7, 8], 33⟩, ⟨4433682909719, 2, [3, 5, 6, 7, 8], 26⟩, ⟨4435763022343, 3, [0, 4, 7], 23⟩, ⟨4435779537431, 2, [0, 4, 6, 7, 8], 25⟩,
  ⟨4435796314647, 3, [0, 4, 7], 23⟩, ⟨4435829869079, 3, [0, 4, 6, 7], 30⟩, ⟨4437910768151, 3, [3, 5, 6, 7], 35⟩, ⟨4437943798295, 3, [2, 3, 5, 8], 39⟩, ⟨4440057727511, 3, [0, 6, 7], 26⟩, ⟨4442221988375, 3, [4, 6, 7, 8], 31⟩,
  ⟨4446500178455, 3, [2, 3, 6, 7], 26⟩, ⟨4450862254615, 3, [3, 4, 7, 9], 22⟩, ⟨4452942629399, 3, [0, 3, 6, 7], 37⟩, ⟨4455090113047, 3, [2, 3, 7, 9], 27⟩, ⟨4455157219863, 3, [0, 6, 7, 8], 28⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound40 : checkSeedIndex localPlan40 localIndex40 = true :=
  index_of_summary_map localPlan40 (by decide +kernel)

private def localTags40 : Array Nat :=
  #[
  3639730985919905678927973802494165374348972149657763858, 392420628758493980944439784474773754271152647786549739559, 392324846325265547220647246051671804135301697610457743398, 102774549030908375012633777707996239332708064308580646948,
  3927078284404075429324747538668298727873147382739898389, 3454101369423717959748391126385283724616434130728255531, 394331827074218683061019251848200540639232331434978312229, 3927078284404075429324747538668223778746346478606815234,
  3454101369401417214549860503243748006343785769222275115, 3448164750196593650599616236533796043023393899333816359, 3735513418747962489246745536482261420731701745344843781, 393953122837435554132652989768029888049060960323003547688,
  4118641688536249953008549040915959536607805817061904384, 3161543817245658422934645408124053435532563431285522476, 102683219702805232165204769415476430528310617232246046754, 3065036388863758716652135595346977382246230462567875633,
  395485634454774846010079277131392622711148127532307578913, 3448164658739854662754040110737961979936566847624773664, 395294103203968601794445156798210325326133503831480209411, 3927078284404075429324747538668223777602414632341471257,
  393378435480716349699965749119815028801030998914644049963, 4501769958324537076477600872235381652551101162167799843, 2975238896807425613685809939164457303363451106718912534, 4501769958324537076477600872235381652551101162167795744,
  3256601346019821719886710449191502730911195022618529814, 102774549030908375012633777707996239332708064308580646948, 3160818821779622329172014361160461220307799260900429845, 3256601254607680160332694323448730689764151289943687202,
  2490341791984624238372873863193497593614628109435600932, 4214425582865943753947872057650424778259874019039772703, 3639730985921287927076915311035177929981734455143170095, 392420628758493980944439784474773754271152647786549739559,
  2490341791983227038932757401960118651868033095640813583, 4214425582865943753947872057650424778259874019039772703, 3639730985921287927071723014176643102353203958813949999, 392420628758493980944439784474773754271152647786549739559,
  395772959830844575615598941666270559501229760498423042062, 3160818821779622329042206860501569177332354595921395744, 3256601254609074637384065376248042122361894338361032738, 2394559450522712679944816512319450129642313672343425052,
  393282654577272017398744588282696780565904081256955445274, 76001745841146988728352
]

private theorem localCoverage40 :
    indexedCliqueCoverage localPlan40 localIndex40 4433615276567 35183551859223 localTags40 = true := by decide +kernel

theorem localCovered40 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615276567 x) (upper : packedSubset x 35183551859223)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan40 localIndex40 localIndexSound40
    localCoverage40 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows40 kept (equal rfl ▸ correct) noClique absent

private def localKeys41 : List Nat := [4433615284759, 4433615546903, 4442205219351]

private def localRows41 : List SemanticReceipt := [(ofCompact SevenBitmap.row256 SevenBitmap.bank256 SevenBitmap.checked256), (ofCompact SevenBitmap.row1248 SevenBitmap.bank1248 SevenBitmap.checked1248), (ofCompact SevenBitmap.row1043 SevenBitmap.bank1043 SevenBitmap.checked1043)]

private theorem alignedRows41 :
    localRows41.map SemanticReceipt.core = localKeys41.map (fun c => c % 2^36) := by rfl

private def localPlan41 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[51]'(by decide), batch0[62]'(by decide), batch1[23]'(by decide),
  batch1[59]'(by decide), batch2[15]'(by decide), batch2[31]'(by decide), batch4[22]'(by decide), batch6[6]'(by decide), batch6[26]'(by decide),
  batch7[55]'(by decide), batch11[3]'(by decide), batch16[12]'(by decide), batch25[31]'(by decide), batch37[59]'(by decide), batch41[48]'(by decide),
  batch43[36]'(by decide), batch53[51]'(by decide)
]
  ears := group54_sharedEarTable
  accepted := localKeys41.contains
  exactCore := true

private def localIndex41 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433648837143, 3, [4, 5, 6, 8], 27⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4437910250007, 3, [0, 7], 25⟩,
  ⟨4571054236183, 2, [3, 4, 7, 8, 9], 19⟩, ⟨5533126904343, 2, [3, 5, 7, 8, 9], 16⟩, ⟨22025801320983, 3, [3, 4, 7, 9], 19⟩, ⟨4433615809047, 2, [3, 4, 5, 6, 7], 29⟩, ⟨4433632061975, 3, [0, 4, 6, 8], 27⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩,
  ⟨4433682393623, 3, [0, 3, 4, 9], 19⟩, ⟨4435762768407, 3, [0, 4, 6, 7], 30⟩, ⟨4450795153943, 3, [0, 3, 4, 7], 15⟩, ⟨4433648839191, 2, [0, 3, 4, 6, 8], 28⟩, ⟨4442205479447, 3, [0, 4, 7], 30⟩, ⟨4450862262807, 2, [0, 3, 4, 6, 7], 23⟩,
  ⟨4459385088535, 2, [0, 3, 4, 6, 7], 23⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound41 : checkSeedIndex localPlan41 localIndex41 = true :=
  index_of_summary_map localPlan41 (by decide +kernel)

private def localTags41 : Array Nat :=
  #[
  3639730985919905678927973802494165374348972149657763858, 392420628758181770511660354641597979015634844415850709031, 102774549030729967689900487910847589818816563055794589702, 3927078284404075429324747538668298727869206733065949191,
  394048902347327231046251190461286097362193472238406860843, 392899532153311874977362960279531241056450565167995752453, 392324853632751432465157111723117292566891227680487837696, 2490341791983227038849679780693146806586631654138515473,
  4214425582865943753947872057650424778259874019039772703, 3639730985921287927030184639308364223070542956245549103, 392420653603709605137009964109152000797540416903535132711, 1396880441299362327822023075827921302065158
]

private theorem localCoverage41 :
    indexedCliqueCoverage localPlan41 localIndex41 4433615284759 35183551867415 localTags41 = true := by decide +kernel

theorem localCovered41 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615284759 x) (upper : packedSubset x 35183551867415)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan41 localIndex41 localIndexSound41
    localCoverage41 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows41 kept (equal rfl ▸ correct) noClique absent

private def localKeys42 : List Nat := [4433615276599, 4433632053815, 4433682385463, 4433699162679, 4437910243895, 4437927021111, 4437977352759, 4437994129975]

private def localRows42 : List SemanticReceipt := [(ofCompact SevenBitmap.row5 SevenBitmap.bank5 SevenBitmap.checked5), (ofCompact SevenBitmap.row229 SevenBitmap.bank229 SevenBitmap.checked229), (ofCompact SevenBitmap.row329 SevenBitmap.bank329 SevenBitmap.checked329), (ofCompact SevenBitmap.row383 SevenBitmap.bank383 SevenBitmap.checked383), (ofCompact SevenBitmap.row816 SevenBitmap.bank816 SevenBitmap.checked816), (ofCompact SevenBitmap.row840 SevenBitmap.bank840 SevenBitmap.checked840), (ofCompact SevenBitmap.row864 SevenBitmap.bank864 SevenBitmap.checked864), (ofCompact SevenBitmap.row885 SevenBitmap.bank885 SevenBitmap.checked885)]

private theorem alignedRows42 :
    localRows42.map SemanticReceipt.core = localKeys42.map (fun c => c % 2^36) := by rfl

private def localPlan42 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[49]'(by decide), batch0[62]'(by decide), batch1[23]'(by decide),
  batch1[26]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide), batch1[55]'(by decide), batch2[10]'(by decide), batch2[27]'(by decide),
  batch2[57]'(by decide), batch3[58]'(by decide), batch4[12]'(by decide), batch6[26]'(by decide), batch7[55]'(by decide), batch10[56]'(by decide),
  batch11[3]'(by decide), batch11[43]'(by decide), batch11[59]'(by decide), batch13[35]'(by decide), batch14[19]'(by decide), batch14[62]'(by decide),
  batch15[46]'(by decide), batch16[0]'(by decide), batch16[54]'(by decide), batch24[42]'(by decide), batch25[31]'(by decide), batch26[48]'(by decide),
  batch27[46]'(by decide), batch34[36]'(by decide), batch34[38]'(by decide), batch37[53]'(by decide), batch38[22]'(by decide), batch40[34]'(by decide),
  batch43[29]'(by decide), batch51[37]'(by decide), batch53[51]'(by decide), batch55[43]'(by decide)
]
  ears := group54_sharedEarTable
  accepted := localKeys42.contains
  exactCore := true

private def localIndex42 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433648830999, 3, [0, 3, 8, 9], 21⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4437910250007, 3, [0, 7], 25⟩,
  ⟨4437910503959, 3, [2, 7, 8, 9], 27⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩,
  ⟨4433615284791, 3, [0, 4, 8, 9], 16⟩, ⟨4433615538727, 3, [4, 7, 8, 9], 24⟩, ⟨4433615800887, 3, [3, 5, 7, 8], 31⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩, ⟨4433682393623, 3, [0, 3, 4, 9], 19⟩, ⟨4435762760247, 3, [0, 4, 7], 25⟩,
  ⟨4435762768407, 3, [0, 4, 6, 7], 30⟩, ⟨4435779537431, 2, [0, 4, 6, 7, 8], 25⟩, ⟨4435829869079, 3, [0, 4, 6, 7], 30⟩, ⟨4437943798295, 3, [2, 3, 5, 8], 39⟩, ⟨4442205211191, 3, [4, 7, 8, 9], 19⟩, ⟨4442221988375, 3, [4, 6, 7, 8], 31⟩,
  ⟨4446500178455, 3, [2, 3, 6, 7], 26⟩, ⟨4450795145783, 3, [4, 7, 8, 9], 28⟩, ⟨4450862252599, 3, [0, 6, 7, 8], 27⟩, ⟨4433632062007, 3, [1, 4, 6, 8], 35⟩, ⟨4433648839191, 2, [0, 3, 4, 6, 8], 28⟩, ⟨4433665608247, 3, [3, 4, 6, 8], 33⟩,
  ⟨4433715939895, 3, [4, 5, 6, 8], 27⟩, ⟨4435763022375, 3, [4, 7, 8], 30⟩, ⟨4435796314663, 2, [1, 3, 4, 6, 8], 26⟩, ⟨4442205471287, 3, [0, 4, 7], 28⟩, ⟨4442238765623, 3, [4, 6, 7, 8], 31⟩, ⟨4450795153975, 3, [1, 4, 7, 8], 24⟩,
  ⟨4459385080375, 3, [3, 4, 6, 7], 33⟩, ⟨4437910252071, 3, [1, 3, 6, 7], 26⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708560290327, 2, [5, 6, 7, 8, 9], 22⟩
]

private theorem localIndexSound42 : checkSeedIndex localPlan42 localIndex42 = true :=
  index_of_summary_map localPlan42 (by decide +kernel)

private def localTags42 : Array Nat :=
  #[
  3543948553069548463693038366298161444731910337900707853, 392516421353927728936459241457476099926642318499453009958, 392420657897561635359780063553535291878868017913623285761, 4118641688536249953008549040915959535464172982657617929,
  394713435449674692206997619264569347547862118008072634412, 3831295851576018959288342646390428755272139659044982784, 392324858017256338673055326007670986308172973871960096809, 394815150117827077711212879718365502244853291095177695258,
  393372517837571048303385370463787204075836583885421019169, 2969248201261499488451901952336794158744739911318963248, 2400554530417455790108962648535301642922659366790299680, 4118641688536249953008549040915959535464155373025296410,
  394527817434225480881871160272390216022950716295451967532, 393372517837571048303385370463787204075836583885421019169, 3065036480051503111034338475565691157546674162588779568, 393372517837571048303385370463787204075836583885421019169,
  3448164658741245417930676179658964613349806243520250928, 393278236389873380727791852136711604978373766539026759717, 2394559359067360023573631585456907711587640984767762470, 395485616917043725180649405110528367691986159194595065882,
  2496297502656703515752517925045651965661631972657725473, 392708014055954857620222955174137608675676218498714959903, 3448164658739854662753715032651046163324459491781382159, 392324858017256338673055326011341210092059613997019037733,
  395677178859564140194039449921137551160638831851405971491, 395964545066826480444802321826195512516527155283517116421, 393282677870333476028161304448851585839971709148690190337, 2298771171487408346266000745988726253540589162975399974,
  395868789032306227255879842471043486018572552689424138265, 75817275304288228478994
]

private theorem localCoverage42 :
    indexedCliqueCoverage localPlan42 localIndex42 4433615276599 35183551867447 localTags42 = true := by decide +kernel

theorem localCovered42 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615276599 x) (upper : packedSubset x 35183551867447)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan42 localIndex42 localIndexSound42
    localCoverage42 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows42 kept (equal rfl ▸ correct) noClique absent

private def localKeys43 : List Nat := [4433615276559, 4433632053775, 4433682385423, 4433699162639, 4437910243855, 4437927021071, 4437977352719, 4437994129935, 4442205211151, 4442272320015]

private def localRows43 : List SemanticReceipt := [(ofCompact SevenBitmap.row2 SevenBitmap.bank2 SevenBitmap.checked2), (ofCompact SevenBitmap.row225 SevenBitmap.bank225 SevenBitmap.checked225), (ofCompact SevenBitmap.row325 SevenBitmap.bank325 SevenBitmap.checked325), (ofCompact SevenBitmap.row379 SevenBitmap.bank379 SevenBitmap.checked379), (ofCompact SevenBitmap.row812 SevenBitmap.bank812 SevenBitmap.checked812), (ofCompact SevenBitmap.row836 SevenBitmap.bank836 SevenBitmap.checked836), (ofCompact SevenBitmap.row860 SevenBitmap.bank860 SevenBitmap.checked860), (ofCompact SevenBitmap.row881 SevenBitmap.bank881 SevenBitmap.checked881), (ofCompact SevenBitmap.row1031 SevenBitmap.bank1031 SevenBitmap.checked1031), (ofCompact SevenBitmap.row1061 SevenBitmap.bank1061 SevenBitmap.checked1061)]

private theorem alignedRows43 :
    localRows43.map SemanticReceipt.core = localKeys43.map (fun c => c % 2^36) := by rfl

private def localPlan43 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[11]'(by decide), batch0[23]'(by decide), batch0[27]'(by decide), batch0[48]'(by decide), batch1[6]'(by decide), batch1[44]'(by decide),
  batch1[50]'(by decide), batch1[54]'(by decide), batch2[6]'(by decide), batch2[8]'(by decide), batch2[14]'(by decide), batch2[30]'(by decide),
  batch4[0]'(by decide), batch6[5]'(by decide), batch6[26]'(by decide), batch7[5]'(by decide), batch7[40]'(by decide), batch8[7]'(by decide),
  batch8[36]'(by decide), batch12[37]'(by decide), batch13[34]'(by decide), batch14[28]'(by decide), batch14[40]'(by decide), batch14[61]'(by decide),
  batch15[2]'(by decide), batch15[45]'(by decide), batch16[11]'(by decide), batch16[50]'(by decide), batch16[52]'(by decide), batch16[57]'(by decide),
  batch17[40]'(by decide), batch17[52]'(by decide), batch17[55]'(by decide), batch17[62]'(by decide), batch18[0]'(by decide), batch18[47]'(by decide),
  batch34[27]'(by decide), batch43[59]'(by decide), batch53[53]'(by decide)
]
  ears := group54_sharedEarTable
  accepted := localKeys43.contains
  exactCore := true

private def localIndex43 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615284751, 3, [1, 3, 4, 9], 27⟩, ⟨4433615538703, 3, [4, 7, 8, 9], 29⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433648830991, 3, [4, 5, 8, 9], 27⟩, ⟨4435762760207, 3, [1, 4, 7], 25⟩, ⟨4450795145743, 3, [4, 7, 8, 9], 21⟩,
  ⟨4502334753295, 3, [3, 4, 8], 21⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩, ⟨5533126904335, 2, [5, 7, 8, 9], 16⟩, ⟨22025801320975, 3, [7, 8, 9], 13⟩,
  ⟨4433615546895, 3, [4, 7, 8], 30⟩, ⟨4433632061967, 3, [1, 4, 6, 8], 35⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩, ⟨4433648837135, 3, [4, 5, 6, 8], 27⟩, ⟨4433665608207, 3, [4, 5, 6, 8], 27⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩,
  ⟨4433715939855, 3, [4, 5, 6, 8], 27⟩, ⟨4437910249999, 3, [1, 7], 25⟩, ⟨4437943798287, 3, [3, 5, 8], 31⟩, ⟨4442205219343, 3, [1, 3, 4, 6], 31⟩, ⟨4442205471247, 3, [1, 4, 7], 23⟩, ⟨4442221988367, 3, [4, 6, 7, 8], 39⟩,
  ⟨4442238765583, 3, [4, 6, 7, 8], 33⟩, ⟨4446500178447, 3, [3, 6, 7], 24⟩, ⟨4450795153935, 3, [4, 6, 7], 23⟩, ⟨4450811922951, 3, [3, 4], 25⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450862254607, 3, [4, 6, 7, 8], 28⟩,
  ⟨4459385080335, 3, [4, 5, 6, 7], 24⟩, ⟨4502334759439, 3, [3, 4, 7, 8], 23⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4502401860111, 2, [1, 3, 4, 6, 8], 21⟩, ⟨4506629718543, 3, [2, 3, 7, 8], 33⟩, ⟨22025801320975, 3, [6, 7, 9], 19⟩,
  ⟨4435762760207, 3, [1, 4, 7, 8], 32⟩, ⟨4502334753295, 3, [3, 4, 7, 8], 36⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound43 : checkSeedIndex localPlan43 localIndex43 = true :=
  index_of_summary_map localPlan43 (by decide +kernel)

private def localTags43 : Array Nat :=
  #[
  3543948553069548463693038366298161444731910337900707853, 393186888153190361824876403546334355284359051625053487142, 3831295851576018959288342651309622975087109022727737352, 392899540922233879931500153019418910174220323389174382633,
  4501769958324537076477600872235381652551101162167799838, 394719418837488044040612358847805458919837316091204735011, 4118641688536249953008549040915959535464155373025300484, 3262581810073056802782681913722391225336721923275423788,
  103349243628032817007516565166126565911807638114572501028, 3735513418747962489246745541430470395163993065940127754, 392995323355061936385814282790058325841080441462768336936, 392899534985506513829601862066463191556281579709128314913,
  3448164658739854662753715032651121611656437944580313116, 393278245159017017351177351200192938706698353006094975013, 3735513418747962489246745541423216729565559369362837513, 392995323355061936385814282790058325841080441462768336936,
  3735513418747962489246745536482261420723257431620784162, 392995323355061936385814282790058325841080441462768336936, 4118641688536249953008549040915959535464172926824812577, 394527846664994151410952649998104216542457310717347299372,
  3448164658739854662753715032651046163324477015248080932, 3454151060076591889080174906801816233352226839604891649, 392414692047788846272123596505689192199424045539934736385, 2394559359065967587987998693935909645445538747124551712,
  392707996517935207267400983684709347281216515357219422234, 393761612047763737291166909275693925627641638175165644831, 17643994222605
]

private theorem localCoverage43 :
    indexedCliqueCoverage localPlan43 localIndex43 4433615276559 35183551867407 localTags43 = true := by decide +kernel

theorem localCovered43 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615276559 x) (upper : packedSubset x 35183551867407)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan43 localIndex43 localIndexSound43
    localCoverage43 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows43 kept (equal rfl ▸ correct) noClique absent

private def localKeys44 : List Nat := [4433615276591, 4433632053807, 4433682385455, 4433699162671, 4437910243887, 4437927021103, 4437977352751, 4437994129967]

private def localRows44 : List SemanticReceipt := [(ofCompact SevenBitmap.row4 SevenBitmap.bank4 SevenBitmap.checked4), (ofCompact SevenBitmap.row228 SevenBitmap.bank228 SevenBitmap.checked228), (ofCompact SevenBitmap.row328 SevenBitmap.bank328 SevenBitmap.checked328), (ofCompact SevenBitmap.row382 SevenBitmap.bank382 SevenBitmap.checked382), (ofCompact SevenBitmap.row815 SevenBitmap.bank815 SevenBitmap.checked815), (ofCompact SevenBitmap.row839 SevenBitmap.bank839 SevenBitmap.checked839), (ofCompact SevenBitmap.row863 SevenBitmap.bank863 SevenBitmap.checked863), (ofCompact SevenBitmap.row884 SevenBitmap.bank884 SevenBitmap.checked884)]

private theorem alignedRows44 :
    localRows44.map SemanticReceipt.core = localKeys44.map (fun c => c % 2^36) := by rfl

private def localPlan44 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[11]'(by decide), batch0[23]'(by decide), batch0[27]'(by decide), batch0[48]'(by decide), batch1[6]'(by decide), batch1[44]'(by decide),
  batch1[50]'(by decide), batch1[54]'(by decide), batch2[6]'(by decide), batch2[8]'(by decide), batch2[14]'(by decide), batch4[0]'(by decide),
  batch6[5]'(by decide), batch6[26]'(by decide), batch8[7]'(by decide), batch8[36]'(by decide), batch12[37]'(by decide), batch13[34]'(by decide),
  batch14[18]'(by decide), batch14[28]'(by decide), batch14[61]'(by decide), batch15[2]'(by decide), batch15[45]'(by decide), batch16[11]'(by decide),
  batch16[50]'(by decide), batch16[52]'(by decide), batch16[57]'(by decide), batch17[40]'(by decide), batch17[47]'(by decide), batch18[47]'(by decide),
  batch25[32]'(by decide), batch26[47]'(by decide), batch34[27]'(by decide), batch37[54]'(by decide), batch40[27]'(by decide), batch40[33]'(by decide),
  batch51[37]'(by decide), batch53[53]'(by decide), batch55[44]'(by decide)
]
  ears := group54_sharedEarTable
  accepted := localKeys44.contains
  exactCore := true

private def localIndex44 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615284751, 3, [1, 3, 4, 9], 27⟩, ⟨4433615538703, 3, [4, 7, 8, 9], 29⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433648830991, 3, [4, 5, 8, 9], 27⟩, ⟨4435762760207, 3, [1, 4, 7], 25⟩, ⟨4450795145743, 3, [4, 7, 8, 9], 21⟩,
  ⟨4502334753295, 3, [3, 4, 8], 21⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩, ⟨5533126904335, 2, [5, 7, 8, 9], 16⟩, ⟨4433615546895, 3, [4, 7, 8], 30⟩,
  ⟨4433632061967, 3, [1, 4, 6, 8], 35⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩, ⟨4433715939855, 3, [4, 5, 6, 8], 27⟩, ⟨4437910249999, 3, [1, 7], 25⟩, ⟨4437943798287, 3, [3, 5, 8], 31⟩,
  ⟨4442205211183, 3, [4, 7, 8, 9], 21⟩, ⟨4442205219343, 3, [1, 3, 4, 6], 31⟩, ⟨4442221988367, 3, [4, 6, 7, 8], 39⟩, ⟨4442238765583, 3, [4, 6, 7, 8], 33⟩, ⟨4446500178447, 3, [3, 6, 7], 24⟩, ⟨4450795153935, 3, [4, 6, 7], 23⟩,
  ⟨4450811922951, 3, [3, 4], 25⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450862254607, 3, [4, 6, 7, 8], 28⟩, ⟨4459385080335, 3, [4, 5, 6, 7], 24⟩, ⟨4502334751279, 3, [5, 7, 8], 27⟩, ⟨22025801320975, 3, [6, 7, 9], 19⟩,
  ⟨4433648839183, 2, [1, 3, 4, 6, 8], 28⟩, ⟨4433665608207, 3, [3, 4, 6, 8], 33⟩, ⟨4435762760207, 3, [1, 4, 7, 8], 32⟩, ⟨4442205473319, 3, [4, 7, 8], 26⟩, ⟨4446567285263, 3, [1, 6, 7, 8], 26⟩, ⟨4450795145743, 3, [3, 4, 7, 9], 31⟩,
  ⟨4437910252071, 3, [1, 3, 6, 7], 26⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩, ⟨4708560290319, 2, [5, 6, 7, 8, 9], 22⟩
]

private theorem localIndexSound44 : checkSeedIndex localPlan44 localIndex44 = true :=
  index_of_summary_map localPlan44 (by decide +kernel)

private def localTags44 : Array Nat :=
  #[
  3543948553069548463693038366298161444731910337900707853, 393186888153190361824969864889787982181672600558979448870, 3166797916256284203680572498245257415453411759555547144, 103257915761141401803409576976451625486148781994592698402,
  2975202358976588438513601699792180822501387452287681591, 4501769958324537076477600872235381652551101162167795744, 3543948553070939899538579450807610680084434645341835293, 3927078284404075429324747538668223778753664866656391186,
  394815191039828323868068903375487808147217935893464350763, 394336281799271135533607310951969268563104913149474639906, 3639730985919905678927973802494165374348989703458394129, 393091105787888962480833507731768077997837042490859323431,
  3927078284404075429324747538668223778751975999617634311, 394623629097220087760774109997094019499265593503191400491, 3927078284404075429324747538668223777602414632610304020, 394623629097220087760774109997094019499265593503191400491,
  4501769958324537076477600872235381652551101162167799828, 395294101742645378591969597566349014126039724572475265053, 395006713431193836348038752821425201250044278563419656194, 395006713431195228124020954209742582899335205269075460132,
  394719410068389017053278141049066386809678008739589787681, 2969248110027757063383897413344231533735790732278566933, 3065036480341410416700977514409536582063413384125153312, 392516424345016218592422510430457210811135113514264428577,
  17601045135379
]

private theorem localCoverage44 :
    indexedCliqueCoverage localPlan44 localIndex44 4433615276591 35183551867439 localTags44 = true := by decide +kernel

theorem localCovered44 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615276591 x) (upper : packedSubset x 35183551867439)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan44 localIndex44 localIndexSound44
    localCoverage44 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows44 kept (equal rfl ▸ correct) noClique absent

private def localKeys45 : List Nat := [4433615276575, 4433632053791, 4433682385439, 4433699162655, 4437910243871, 4437927021087, 4437977352735, 4437994129951]

private def localRows45 : List SemanticReceipt := [(ofCompact SevenBitmap.row3 SevenBitmap.bank3 SevenBitmap.checked3), (ofCompact SevenBitmap.row227 SevenBitmap.bank227 SevenBitmap.checked227), (ofCompact SevenBitmap.row327 SevenBitmap.bank327 SevenBitmap.checked327), (ofCompact SevenBitmap.row381 SevenBitmap.bank381 SevenBitmap.checked381), (ofCompact SevenBitmap.row814 SevenBitmap.bank814 SevenBitmap.checked814), (ofCompact SevenBitmap.row838 SevenBitmap.bank838 SevenBitmap.checked838), (ofCompact SevenBitmap.row862 SevenBitmap.bank862 SevenBitmap.checked862), (ofCompact SevenBitmap.row883 SevenBitmap.bank883 SevenBitmap.checked883)]

private theorem alignedRows45 :
    localRows45.map SemanticReceipt.core = localKeys45.map (fun c => c % 2^36) := by rfl

private def localPlan45 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[11]'(by decide), batch0[23]'(by decide), batch0[27]'(by decide),
  batch0[48]'(by decide), batch0[62]'(by decide), batch1[6]'(by decide), batch1[23]'(by decide), batch1[44]'(by decide), batch1[47]'(by decide),
  batch1[48]'(by decide), batch1[54]'(by decide), batch2[14]'(by decide), batch2[31]'(by decide), batch4[0]'(by decide), batch6[5]'(by decide),
  batch6[26]'(by decide), batch8[36]'(by decide), batch11[3]'(by decide), batch11[43]'(by decide), batch11[59]'(by decide), batch13[34]'(by decide),
  batch14[17]'(by decide), batch14[28]'(by decide), batch14[61]'(by decide), batch15[2]'(by decide), batch15[45]'(by decide), batch15[46]'(by decide),
  batch16[11]'(by decide), batch16[53]'(by decide), batch16[57]'(by decide), batch17[28]'(by decide), batch17[40]'(by decide), batch25[31]'(by decide),
  batch26[47]'(by decide), batch34[27]'(by decide), batch37[52]'(by decide), batch51[39]'(by decide), batch53[51]'(by decide), batch55[43]'(by decide)
]
  ears := group54_sharedEarTable
  accepted := localKeys45.contains
  exactCore := true

private def localIndex45 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615284751, 3, [1, 3, 4, 9], 27⟩, ⟨4433615538703, 3, [4, 7, 8, 9], 29⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩,
  ⟨4433648830991, 3, [4, 5, 8, 9], 27⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435762760207, 3, [1, 4, 7], 25⟩, ⟨4437910250007, 3, [0, 7], 25⟩, ⟨4450795145743, 3, [4, 7, 8, 9], 21⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩,
  ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨5533126904335, 2, [5, 7, 8, 9], 16⟩, ⟨22025801320983, 3, [3, 4, 7, 9], 19⟩, ⟨4433615546895, 3, [4, 7, 8], 30⟩, ⟨4433632061967, 3, [1, 4, 6, 8], 35⟩,
  ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩, ⟨4433715939855, 3, [4, 5, 6, 8], 27⟩, ⟨4435762768407, 3, [0, 4, 6, 7], 30⟩, ⟨4435779537431, 2, [0, 4, 6, 7, 8], 25⟩, ⟨4435829869079, 3, [0, 4, 6, 7], 30⟩, ⟨4437943798287, 3, [3, 5, 8], 31⟩,
  ⟨4442205211167, 3, [4, 7, 8, 9], 21⟩, ⟨4442205219343, 3, [1, 3, 4, 6], 31⟩, ⟨4442221988367, 3, [4, 6, 7, 8], 39⟩, ⟨4442238765583, 3, [4, 6, 7, 8], 33⟩, ⟨4446500178447, 3, [3, 6, 7], 24⟩, ⟨4446500178455, 3, [2, 3, 6, 7], 26⟩,
  ⟨4450795153935, 3, [4, 6, 7], 23⟩, ⟨4450862252575, 3, [2, 6, 7, 8], 23⟩, ⟨4450862254607, 3, [4, 6, 7, 8], 28⟩, ⟨4455090113047, 3, [2, 3, 7, 9], 27⟩, ⟨4459385080335, 3, [4, 5, 6, 7], 24⟩, ⟨4433648839191, 2, [0, 3, 4, 6, 8], 28⟩,
  ⟨4433665608207, 3, [3, 4, 6, 8], 33⟩, ⟨4435762760207, 3, [1, 4, 7, 8], 32⟩, ⟨4442205471263, 3, [1, 4, 7], 28⟩, ⟨4437910250007, 3, [0, 6, 7], 33⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708560290327, 2, [5, 6, 7, 8, 9], 22⟩
]

private theorem localIndexSound45 : checkSeedIndex localPlan45 localIndex45 = true :=
  index_of_summary_map localPlan45 (by decide +kernel)

private def localTags45 : Array Nat :=
  #[
  3448164658739854662753715032651046163324459491512877061, 393661369044233482760119599538211246735110889151276646437, 395581397888593151410389527789867900528302876790630715394, 393755641722787520517974957220574781371741268665966919713,
  393091133556198102171812380613378833859515784803061793846, 4214425582865943753947872057650424778259874019039772703, 3448164750040488434251761999892444802202199385042780207, 3831295851576018959288342646390504314280061336517345317,
  392324863863262900927417711480882296806344946519349329961, 393474216519501140816572927502039123133426474678593851424, 3543948553069548463693038366298161445883442137388224539, 392516427200068084772977068724129565192172053868145213478,
  3831295851576018959288342646390504203602693063168561153, 392324863863262900927417711480882296806344946519349329961, 3831295851576018959288342646390428755272139676224983051, 392324863863262900927417711480882296806344946519349329961,
  4214425582865943753947872057650424778259874019307819019, 394336283260393659196436657982356050500207092609510735919, 392702034961701200433065786573279799759915476177666773028, 392702035052288211357904214656055958060803565291655401472,
  392324850619183442838620400134966658328708416670711746560, 2490341791983227017628761727589427778527937034284896268, 2975225742712875024506654277110985160885294108417982495, 393953172528892642937834727432806462254084084576211238944,
  1163299223184098922501
]

private theorem localCoverage45 :
    indexedCliqueCoverage localPlan45 localIndex45 4433615276575 35183551867455 localTags45 = true := by decide +kernel

theorem localCovered45 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615276575 x) (upper : packedSubset x 35183551867455)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan45 localIndex45 localIndexSound45
    localCoverage45 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows45 kept (equal rfl ▸ correct) noClique absent

private def localKeys46 : List Nat := [4433615276823, 4433615538967, 4433615801111]

private def localRows46 : List SemanticReceipt := [(ofCompact SevenBitmap.row7 SevenBitmap.bank7 SevenBitmap.checked7), (ofCompact SevenBitmap.row1244 SevenBitmap.bank1244 SevenBitmap.checked1244), (ofCompact SevenBitmap.row1274 SevenBitmap.bank1274 SevenBitmap.checked1274)]

private theorem alignedRows46 :
    localRows46.map SemanticReceipt.core = localKeys46.map (fun c => c % 2^36) := by rfl

private def localPlan46 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[49]'(by decide), batch0[58]'(by decide), batch0[62]'(by decide),
  batch1[14]'(by decide), batch1[18]'(by decide), batch1[23]'(by decide), batch1[32]'(by decide), batch1[35]'(by decide), batch1[36]'(by decide),
  batch1[48]'(by decide), batch1[55]'(by decide), batch1[60]'(by decide), batch1[61]'(by decide), batch2[0]'(by decide), batch2[4]'(by decide),
  batch2[10]'(by decide), batch2[13]'(by decide), batch2[29]'(by decide), batch2[46]'(by decide), batch2[60]'(by decide), batch3[58]'(by decide),
  batch3[63]'(by decide), batch4[12]'(by decide), batch4[21]'(by decide), batch6[1]'(by decide), batch6[4]'(by decide), batch6[25]'(by decide),
  batch6[34]'(by decide), batch7[14]'(by decide), batch7[19]'(by decide), batch7[39]'(by decide), batch8[12]'(by decide), batch10[58]'(by decide),
  batch11[2]'(by decide), batch11[3]'(by decide), batch11[58]'(by decide), batch12[36]'(by decide), batch12[55]'(by decide), batch12[60]'(by decide),
  batch13[33]'(by decide), batch14[2]'(by decide), batch15[44]'(by decide), batch16[3]'(by decide), batch16[10]'(by decide), batch16[25]'(by decide),
  batch16[54]'(by decide), batch16[56]'(by decide), batch17[15]'(by decide), batch17[27]'(by decide), batch17[39]'(by decide), batch18[7]'(by decide),
  batch21[20]'(by decide), batch24[41]'(by decide), batch25[23]'(by decide), batch25[30]'(by decide), batch26[63]'(by decide), batch34[28]'(by decide),
  batch34[36]'(by decide), batch34[38]'(by decide), batch36[8]'(by decide), batch37[21]'(by decide), batch37[53]'(by decide), batch38[22]'(by decide),
  batch38[42]'(by decide), batch47[14]'(by decide), batch51[6]'(by decide), batch51[37]'(by decide), batch52[13]'(by decide), batch53[51]'(by decide)
]
  ears := group54_sharedEarTable
  accepted := localKeys46.contains
  exactCore := true

private def localIndex46 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433648830999, 3, [0, 3, 8, 9], 21⟩, ⟨4433682383639, 3, [0, 3, 8, 9], 19⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩,
  ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩, ⟨4435796312599, 3, [0, 3, 4, 9], 26⟩, ⟨4437910250007, 3, [0, 7], 25⟩, ⟨4442205209367, 3, [0, 3, 8, 9], 19⟩, ⟨4442205471255, 3, [0, 4, 7], 23⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩,
  ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054490135, 3, [5, 7, 8, 9], 21⟩, ⟨4571054752279, 3, [3, 5, 7, 9], 21⟩, ⟨4571121336855, 2, [0, 3, 4, 8, 9], 19⟩, ⟨4579644162583, 2, [0, 3, 7, 8, 9], 19⟩,
  ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533126902551, 3, [0, 3, 8, 9], 21⟩, ⟨22025801319191, 3, [0, 3, 8, 9], 21⟩, ⟨4433615276855, 3, [3, 4, 8, 9], 16⟩, ⟨4433615285015, 2, [0, 3, 4, 8, 9], 21⟩, ⟨4433615538727, 3, [4, 7, 8, 9], 24⟩,
  ⟨4433615545111, 3, [0, 4, 5, 8], 37⟩, ⟨4433615800887, 3, [3, 5, 7, 8], 31⟩, ⟨4433615807255, 2, [1, 3, 4, 5, 8], 29⟩, ⟨4433632054039, 3, [3, 4, 6, 8], 27⟩, ⟨4433632060183, 3, [1, 3, 4, 8], 29⟩, ⟨4433632314135, 3, [4, 7, 8], 30⟩,
  ⟨4433632576279, 3, [5, 6, 7, 8], 31⟩, ⟨4433649091351, 3, [0, 5, 8, 9], 23⟩, ⟨4433649355287, 3, [3, 5, 7, 8], 33⟩, ⟨4433665606423, 3, [0, 3, 6, 8], 31⟩, ⟨4433682909719, 2, [3, 5, 6, 7, 8], 26⟩, ⟨4435762760471, 3, [0, 4, 7], 23⟩,
  ⟨4435762766615, 3, [0, 4, 8], 26⟩, ⟨4435762768407, 3, [0, 4, 6, 7], 30⟩, ⟨4435829867287, 3, [0, 6, 7, 8], 31⟩, ⟨4437910244119, 3, [3, 7, 8, 9], 31⟩, ⟨4437910504215, 2, [0, 3, 5, 7, 8], 24⟩, ⟨4437910768151, 3, [3, 5, 6, 7], 35⟩,
  ⟨4437943796503, 3, [0, 3, 5, 8], 27⟩, ⟨4440057725719, 3, [0, 3, 7, 8], 26⟩, ⟨4446500176663, 3, [0, 3, 7, 8], 35⟩, ⟨4450795146007, 3, [0, 3, 7, 8], 23⟩, ⟨4450795152151, 2, [1, 3, 4, 7, 8], 22⟩, ⟨4450795406103, 3, [0, 5, 7, 8], 29⟩,
  ⟨4450862252599, 3, [0, 6, 7, 8], 27⟩, ⟨4450862252823, 2, [0, 3, 6, 7, 8], 22⟩, ⟨4451868885783, 3, [0, 3, 7, 8], 26⟩, ⟨4455090111255, 3, [0, 3, 7, 8], 27⟩, ⟨4459385078551, 3, [0, 3, 7, 8], 37⟩, ⟨4571054230295, 3, [3, 7, 8, 9], 20⟩,
  ⟨4433616063255, 3, [3, 5, 7, 8], 25⟩, ⟨4433632054071, 3, [3, 4, 6, 8], 31⟩, ⟨4433648831255, 3, [0, 3, 8, 9], 23⟩, ⟨4433648837399, 2, [1, 3, 4, 6, 8], 28⟩, ⟨4433682393879, 3, [3, 4, 6, 8], 23⟩, ⟨4435762760487, 3, [0, 4, 7, 8], 26⟩,
  ⟨4435763022375, 3, [4, 7, 8], 30⟩, ⟨4435796314663, 2, [1, 3, 4, 6, 8], 26⟩, ⟨4437977352983, 3, [3, 6, 7, 8], 31⟩, ⟨4442205211447, 3, [3, 4, 8, 9], 23⟩, ⟨4442205471287, 3, [0, 4, 7], 28⟩, ⟨4442238765623, 3, [4, 6, 7, 8], 31⟩,
  ⟨4442272326423, 2, [1, 3, 4, 6, 8], 24⟩, ⟨4433715939895, 3, [3, 4, 6, 8], 33⟩, ⟨4435763544599, 3, [0, 4, 5, 7], 41⟩, ⟨4437910252071, 3, [1, 3, 6, 7], 26⟩, ⟨4442305874711, 3, [0, 3, 6, 8], 29⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound46 : checkSeedIndex localPlan46 localIndex46 = true :=
  index_of_summary_map localPlan46 (by decide +kernel)

private def localTags46 : Array Nat :=
  #[
  3160818821779622307883271846162057882137265992555692036, 102683216779801957503398933008106765095744577920380960802, 393180942741291968619562009285259341800339275121891148849, 3071041790859107339958426264850285973632572308231098369,
  3543948553069548463693038371270549360995225684574142497, 392702039346295316767718900790747726334220703429680168998, 3256601254607680139049469896487926509845204648971014215, 3160818913370171892008479924227804517218871357068214308,
  3160818821781021570176521440536531949549190319914024994, 2304777943505353567752998855769024517576821499947647010, 3927078284404075429324747538668223777602414632341471257, 396634988572739125201517677628614015745179358582893445163,
  3065036388862362857052744228599975546624282480781889547, 394234546579308110786211940666559252991622124641649295393, 396156152406682603192691664130385424840776989116478850096, 392803808181353519797850366429659596618974309774348320800,
  393276720789527295426697188484351066288591884327409614874, 3448164749616774275448204628570937023191597510017421312, 397491077680833649174215441274739914426588335668360908807, 3065036388862362857052744223633708224306590655713644584,
  393091159863227570384958550324625277321536687946520985633, 395006795366653083302902636550493632288292014317897715748, 3256601254607680139049144342970379946981235082938290202, 393569998952219080897216543493252985602242966530879193124,
  392324901771740749420222863371967071806609587556655632384, 392702039346295316767718900785781384098527192093523972147, 395964612387447737593552380010867310669436066263105343559, 398167545497788822960820774834398451172151471688441069594,
  3448164658739854662753715032651046163324477114034884675, 3256601254607680139049467281956145521480152671938678807, 1819864853710489624755250292593393787209534234288390180, 3262606655467092040054025288299036502824723262989729816,
  394426092445175325398718926983789032303323436332862537764, 1401984749498501614835642245347491904884736
]

private theorem localCoverage46 :
    indexedCliqueCoverage localPlan46 localIndex46 4433615276807 35183551867703 localTags46 = true := by decide +kernel

theorem localCovered46 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615276807 x) (upper : packedSubset x 35183551867703)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan46 localIndex46 localIndexSound46
    localCoverage46 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows46 kept (equal rfl ▸ correct) noClique absent

private def localKeys47 : List Nat := []

private def localRows47 : List SemanticReceipt := []

private theorem alignedRows47 :
    localRows47.map SemanticReceipt.core = localKeys47.map (fun c => c % 2^36) := by rfl

private def localPlan47 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[7]'(by decide), batch0[23]'(by decide), batch0[27]'(by decide), batch0[48]'(by decide),
  batch0[62]'(by decide), batch1[6]'(by decide), batch1[48]'(by decide), batch1[50]'(by decide), batch1[54]'(by decide), batch2[6]'(by decide),
  batch2[59]'(by decide), batch3[63]'(by decide), batch6[0]'(by decide), batch6[5]'(by decide), batch6[25]'(by decide), batch6[26]'(by decide),
  batch8[7]'(by decide), batch8[36]'(by decide), batch11[58]'(by decide), batch12[35]'(by decide), batch12[55]'(by decide), batch13[33]'(by decide),
  batch13[34]'(by decide), batch14[22]'(by decide), batch15[2]'(by decide), batch15[44]'(by decide), batch15[45]'(by decide), batch16[2]'(by decide),
  batch17[47]'(by decide), batch17[55]'(by decide), batch17[62]'(by decide), batch18[0]'(by decide), batch18[1]'(by decide), batch20[44]'(by decide),
  batch24[39]'(by decide), batch24[40]'(by decide), batch25[30]'(by decide), batch25[32]'(by decide), batch26[47]'(by decide), batch34[27]'(by decide),
  batch35[58]'(by decide), batch36[7]'(by decide), batch37[20]'(by decide), batch37[52]'(by decide), batch37[54]'(by decide), batch37[56]'(by decide),
  batch38[38]'(by decide), batch40[12]'(by decide), batch43[59]'(by decide), batch46[35]'(by decide), batch47[13]'(by decide), batch53[51]'(by decide),
  batch53[53]'(by decide)
]
  ears := group54_sharedEarTable
  accepted := localKeys47.contains
  exactCore := true

private def localIndex47 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4433615276815, 3, [3, 4, 8, 9], 19⟩, ⟨4433615538703, 3, [4, 7, 8, 9], 29⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433648830991, 3, [4, 5, 8, 9], 27⟩,
  ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435762760207, 3, [1, 4, 7], 25⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4502334753295, 3, [3, 4, 8], 21⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩,
  ⟨4433615285007, 3, [1, 3, 4, 8], 27⟩, ⟨4433615545111, 3, [0, 4, 5, 8], 37⟩, ⟨4433632054031, 3, [3, 4, 6, 8], 27⟩, ⟨4433632061967, 3, [1, 4, 6, 8], 35⟩, ⟨4433632314135, 3, [4, 7, 8], 30⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩,
  ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩, ⟨4433715939855, 3, [4, 5, 6, 8], 27⟩, ⟨4435829867287, 3, [0, 6, 7, 8], 31⟩, ⟨4436836502287, 3, [2, 3, 8, 9], 27⟩, ⟨4437910504215, 2, [0, 3, 5, 7, 8], 24⟩, ⟨4437943796503, 3, [0, 3, 5, 8], 27⟩,
  ⟨4437943798287, 3, [3, 5, 8], 31⟩, ⟨4442205211407, 3, [4, 7, 8, 9], 21⟩, ⟨4442238765583, 3, [4, 6, 7, 8], 33⟩, ⟨4446500176663, 3, [0, 3, 7, 8], 35⟩, ⟨4446500178447, 3, [3, 6, 7], 24⟩, ⟨4450795145999, 3, [3, 4, 7, 8], 31⟩,
  ⟨4502334751279, 3, [5, 7, 8], 27⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4502401860111, 2, [1, 3, 4, 6, 8], 21⟩, ⟨4506629718543, 3, [2, 3, 7, 8], 33⟩, ⟨4510924685839, 3, [1, 3, 7], 25⟩, ⟨4433615547143, 3, [0, 3, 4, 8], 37⟩,
  ⟨4433632054047, 3, [3, 4, 6, 8], 31⟩, ⟨4433632054063, 3, [3, 4, 6, 8], 31⟩, ⟨4433648837399, 2, [1, 3, 4, 6, 8], 28⟩, ⟨4433648839183, 2, [1, 3, 4, 6, 8], 28⟩, ⟨4433665608207, 3, [3, 4, 6, 8], 33⟩, ⟨4435762760207, 3, [1, 4, 7, 8], 32⟩,
  ⟨4437910506247, 2, [0, 3, 5, 7, 8], 25⟩, ⟨4436903611151, 3, [2, 3, 6, 8], 27⟩, ⟨4442205211407, 3, [3, 4, 8, 9], 25⟩, ⟨4442205471263, 3, [1, 4, 7], 28⟩, ⟨4442205473319, 3, [4, 7, 8], 26⟩, ⟨4442205473295, 3, [4, 7, 8], 30⟩,
  ⟨4442272320271, 3, [3, 4, 6, 8], 25⟩, ⟨4446500176655, 3, [1, 3, 7, 8], 35⟩, ⟨4502334753295, 3, [3, 4, 7, 8], 36⟩, ⟨4433682393871, 3, [3, 4, 6, 8], 31⟩, ⟨4433715939855, 3, [3, 4, 6, 8], 33⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩,
  ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound47 : checkSeedIndex localPlan47 localIndex47 = true :=
  index_of_summary_map localPlan47 (by decide +kernel)

private def localTags47 : Array Nat :=
  #[
  3256601254607680139049144342970379946981235082668605444, 3166800839393365718654161091034590402029787324612935716, 3448164658739854662754038050825079404883519399543439394, 2969248201729821603100249364672134627945591114163421221,
  2400538454100152877769202068051964534211487846014976032, 3448164658739854662753715032651046163324477023839588366, 3256601254607680139049468311899288653232566429199503363, 1819864853242169892265202509166103617051787976377565220,
  2394559359065967566777467690596835159418282952260911128, 395198288618104525044243105416529440073038498273033125914, 395102536877054778833644176681002552823859329671029198877, 397497020146669446670519814001758163672183619222646624305,
  3256601254607680139049470134149444443626958236028637195, 2298771171264404297228980670794861360077849114255360036, 396347712888214308563082663485650124265449692012947832857, 394815192501842876615853028458976142484663144471898230825,
  397209691847483551707287636691916835210949371967729897496, 2969248110027757063383897408405693855178262903855714343, 3262581809939253352402252300163756456581626610160042016, 396251904148379071013902274641741131329323567874961047588,
  393282656039444059291512386347460465619025380995900637215, 392797815933005318486713183262476769550679940164484927488, 2490341791983227038823719960242736205436143711298260992, 392899590613601771865242902497799963887229689122204418079,
  396251896840803984845942310791397550244826046383425257498, 393761614971480632715516450403742529144717331103344496646, 270852231172
]

private theorem localCoverage47 :
    indexedCliqueCoverage localPlan47 localIndex47 4433615276815 35183551867711 localTags47 = true := by decide +kernel

theorem localCovered47 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615276815 x) (upper : packedSubset x 35183551867711)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan47 localIndex47 localIndexSound47
    localCoverage47 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows47 kept (equal rfl ▸ correct) noClique absent

end RamseyC11.CliqueProfiles.Ear3Length7
end
