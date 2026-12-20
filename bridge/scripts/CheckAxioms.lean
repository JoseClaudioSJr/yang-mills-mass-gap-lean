import HB114Final
import HB114Faithful
import Pure1E8
import Pure3

-- Main conditional bridge (seed data => energy and mass gap for the selected phase).
#print axioms HB114.bridge_of_realizes
#print axioms HB114.bridge_of_SeedG
-- Corollary under the stronger rectangular seed hypothesis.
#print axioms HB114.bridge_HB114
-- Seed amplification (E8 machine) and physical sectors.
#print axioms Pure1.rect_seed_to_4L
#print axioms Pure1.rect_seed_S1_S2
#print axioms Pure3.wilson_S1_S2_sectors
